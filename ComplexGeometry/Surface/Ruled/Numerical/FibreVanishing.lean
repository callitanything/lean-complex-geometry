module

public import ComplexGeometry.Surface.Ruled.Numerical.FibreDegree
public import ComplexGeometry.Divisor.Hypersurface.Cohomology
public import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Curve.Degree.CurveEulerChar

/-!
# Vanishing on the Cartier fibres of a holomorphic projective line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsHolomorphicFibreBundle

open Module LineCocycle CurveDivisor

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

omit [Nontrivial B] [ConnectedSpace X] in
theorem subsingleton_sphere_fibre_line
    (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} (L : LineCocycle E X ι) (q : ℕ)
    (hd : -1 ≤ ((line (point b)).pullback h.1).intersectionNumber d L)
    (h₀ : q = 0 → ((line (point b)).pullback h.1).intersectionNumber d L < 0) (c : B) :
    Subsingleton (moduleCohomology (divisorModule (fibreDivisorSection h.1 c) L) q) := by
  obtain ⟨i,hi,he⟩ := h.rational_fibres c
  have hs : IsDefiningSection (fibreDivisorSection h.1 c) (range i) := by
    rw [he]
    exact isDefiningSection_fibreDivisorSection h.1 c (fun x _ ↦ h.surjective_mfderiv x)
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  let u := hs.divisorCohomologyEquiv L hi.holomorphic e
    (hi.holomorphic.continuous.isClosedEmbedding hi.embedding.injective) hi.immersion q
  let A := L.pullback hi.holomorphic
  have hdeg : A.degree = ((line (point b)).pullback h.1).intersectionNumber d L :=
    h.degree_sphere_fibre d b c hi he L
  suffices Subsingleton (A.cohomology q) from u.injective.subsingleton
  match q with
  | 0 =>
    let := A.finiteDimensional_cohomology 0
    apply (Module.finrank_zero_iff (R := ℂ)).mp
    rw [A.cohomologyZero.finrank_eq]
    exact A.finrank_eq_zero_of_degree_neg (hdeg.trans_lt (h₀ rfl))
  | 1 =>
    have hg : curveGenus RiemannSphere = 0 :=
      (curveGenus_eq_zero_iff_sphere _).mpr ⟨Diffeomorph.refl _ _ _⟩
    apply A.subsingleton_cohomology_one_of_degree_gt
    rw [hg,hdeg]
    omega
  | n+2 => exact A.subsingleton_cohomology_curve _ (by omega)

end ComplexGeometry.IsHolomorphicFibreBundle
