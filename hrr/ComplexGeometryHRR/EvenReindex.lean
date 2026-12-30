/-
The base convolution follows AtiyahSinger/Analysis/BaseCohomologicalIndexTheorem.lean,
Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Transport only the grading indices.
-/
module

public import ComplexGeometryHRR.EvenConvolution

@[expose] public section

/-! Keep the actual real tangent model fixed while identifying its dimension
with twice the complex dimension. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger CategoryTheory

variable {X : Type} [TopologicalSpace X] {m : ℕ} (n : ℕ)
  {H : ℕ → ModuleCat.{0} ℚ}
  (push : ∀ p : ℕ, H (p + m) →ₗ[ℚ] singularCohomology ℚ X p)
  (ch : ∀ t : ℕ, H (2 * t)) (b : ∀ k : ℕ, singularCohomology ℚ X (2 * k))

def ordinaryDegree {p q : ℕ} (h : p = q) :
    singularCohomology ℚ X p →ₗ[ℚ] singularCohomology ℚ X q :=
  (eqToIso (congrArg (singularCohomology ℚ X) h)).hom.hom

def integratedWeight (h : m = 2 * n) (i : ℕ) : singularCohomology ℚ X (2 * i) :=
  push (2 * i) ((eqToIso (by congr 1; omega) :
    H (2 * (n + i)) ≅ H (2 * i + m)).hom (ch (n + i)))

theorem top_degree_convolution (hm : m = 2 * n) :
    ordinaryDegree hm
      (∑ k : Fin (m / 2 + 1),
        (eqToIso (by congr 1; omega) :
          singularCohomology ℚ X ((m - 2 * k.val) + 2 * k.val) ≅
            singularCohomology ℚ X m).hom
          (singularCohomologyCup ℚ X (m - 2 * k.val) (2 * k.val)
            (push (m - 2 * k.val)
              ((eqToIso (by congr 1; omega) :
                  H (2 * (m - k.val)) ≅ H ((m - 2 * k.val) + m)).hom
                (ch (m - k.val))))
            (b k.val))) =
    cupSeries (integratedWeight n push ch hm) b n := by
  subst m
  exact even_base_convolution n push ch b

end IndexInterop
