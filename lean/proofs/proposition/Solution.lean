import Target

-- The thirteen points of the Lee ball lie in this finite square.
private def coefficients (q : Fin 5 × Fin 5) : ℤ × ℤ :=
  ((q.1.val : ℤ) - 2, (q.2.val : ℤ) - 2)

private theorem coefficients_cover (p : ℤ × ℤ) (hp : |p.1| + |p.2| ≤ 2) :
    ∃ q : Fin 5 × Fin 5, coefficients q = p := by
  have h₁ : |p.1| ≤ 2 := by linarith [abs_nonneg p.2]
  have h₂ : |p.2| ≤ 2 := by linarith [abs_nonneg p.1]
  have hb₁ := abs_le.mp h₁
  have hb₂ := abs_le.mp h₂
  let q : Fin 5 × Fin 5 :=
    (⟨(p.1 + 2).toNat, by omega⟩, ⟨(p.2 + 2).toNat, by omega⟩)
  refine ⟨q, ?_⟩
  apply Prod.ext <;> dsimp [q, coefficients] <;> omega

private theorem finite_bijection :
    ∀ g : ZMod 13, ∃! q : Fin 5 × Fin 5,
      |(coefficients q).1| + |(coefficients q).2| ≤ 2 ∧
        (coefficients q).1 • (2 : ZMod 13) + (coefficients q).2 • 10 = g := by
  let good (g : ZMod 13) (q : Fin 5 × Fin 5) : Prop :=
    |(coefficients q).1| + |(coefficients q).2| ≤ 2 ∧
      (coefficients q).1 • (2 : ZMod 13) + (coefficients q).2 • 10 = g
  change ∀ g : ZMod 13, ∃ q, good g q ∧ ∀ r, good g r → r = q
  let (g : ZMod 13) (q : Fin 5 × Fin 5) : Decidable (good g q) := by
    dsimp [good]
    infer_instance
  decide

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨by decide, ?_⟩, by decide, ?_, ?_⟩
  · intro g
    obtain ⟨q, hq, hu⟩ := finite_bijection g
    refine ⟨coefficients q, hq, ?_⟩
    intro p hp
    obtain ⟨r, rfl⟩ := coefficients_cover p hp.1
    exact congrArg coefficients (hu r hp)
  · change IsUnit (5 : ZMod 13)
    exact ⟨⟨5, 8, by decide, by decide⟩, rfl⟩
  · intro d hd
    interval_cases d <;> decide
