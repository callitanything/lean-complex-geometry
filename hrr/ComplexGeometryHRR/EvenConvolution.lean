module

public import ComplexGeometryHRR.ToddSeries

@[expose] public section

/-! Reindex the oriented base formula by complex degree. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger CategoryTheory

variable {X : Type} [TopologicalSpace X]

private theorem degree_shift_twice {p q r : ℕ} (hpq : p = q) (hqr : q = r)
    (x : singularCohomology ℚ X p) :
    (eqToIso (congrArg (singularCohomology ℚ X) hqr)).hom
      ((eqToIso (congrArg (singularCohomology ℚ X) hpq)).hom x) =
    (eqToIso (congrArg (singularCohomology ℚ X) (hpq.trans hqr))).hom x := by
  subst q r
  rfl

variable (d : ℕ) {H : ℕ → ModuleCat.{0} ℚ}
  (push : ∀ p : ℕ, H (p + 2 * d) →ₗ[ℚ] singularCohomology ℚ X p)
  (ch : ∀ t : ℕ, H (2 * t)) (b : ∀ k : ℕ, singularCohomology ℚ X (2 * k))

/-- Fibre integration of a character of weight d + j. -/
def characterAfterIntegration (j : ℕ) : singularCohomology ℚ X (2 * j) :=
  push (2 * j)
    ((eqToIso (by congr 1; omega) : H (2 * (d + j)) ≅ H (2 * j + 2 * d)).hom (ch (d + j)))

private theorem even_weight_term {p t k i j : ℕ} (hp : p = 2 * i) (ht : t = d + i)
    (hk : k = j) (hij : i + j = d) :
    (eqToIso (by congr 1; omega) :
      singularCohomology ℚ X (p + 2 * k) ≅ singularCohomology ℚ X (2 * d)).hom
      (singularCohomologyCup ℚ X p (2 * k)
        (push p ((eqToIso (by congr 1; omega) : H (2 * t) ≅ H (p + 2 * d)).hom (ch t)))
        (b k)) =
    (eqToIso (by congr 1; omega) :
      singularCohomology ℚ X (2 * (i + j)) ≅ singularCohomology ℚ X (2 * d)).hom
      (singularCohomologyEvenCup ℚ X i j (characterAfterIntegration d push ch i) (b j)) := by
  subst p t k
  exact (degree_shift_twice (show 2 * i + 2 * j = 2 * (i + j) by omega)
    (congrArg (2 * ·) hij)
    (singularCohomologyCup ℚ X (2 * i) (2 * j) (characterAfterIntegration d push ch i)
      (b j))).symm

/-- The fibre integration and the second factor retain their order in every summand. -/
theorem even_base_convolution :
    (∑ k : Fin (2 * d / 2 + 1),
      (eqToIso (by congr 1; omega) :
        singularCohomology ℚ X ((2 * d - 2 * k.val) + 2 * k.val) ≅
          singularCohomology ℚ X (2 * d)).hom
        (singularCohomologyCup ℚ X (2 * d - 2 * k.val) (2 * k.val)
          (push (2 * d - 2 * k.val)
            ((eqToIso (by congr 1; omega) :
                H (2 * (2 * d - k.val)) ≅ H ((2 * d - 2 * k.val) + 2 * d)).hom
              (ch (2 * d - k.val))))
          (b k.val))) =
    cupSeries (characterAfterIntegration d push ch) b d := by
  let e : Fin (2 * d / 2 + 1) ≃ Fin (d + 1) :=
    (finCongr (by omega)).trans Fin.revPerm
  unfold cupSeries
  refine Fintype.sum_equiv e _ _ ?_
  intro k
  have hi : (e k).val = d - k.val := by
    change (Fin.rev ((finCongr (by omega) : Fin (2 * d / 2 + 1) ≃ Fin (d + 1)) k)).val = _
    rw [Fin.val_rev]
    simp
  exact even_weight_term d push ch b (i := (e k).val) (j := d - (e k).val)
    (p := 2 * d - 2 * k.val) (t := 2 * d - k.val) (k := k.val)
    (by omega) (by omega) (by omega) (by omega)

end IndexInterop
