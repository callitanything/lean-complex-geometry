module

public import ComplexGeometry.Surface.Ruled.Rational.IsotropicPair
public import ComplexGeometry.Surface.Ruled.BundleCriterion
public import ComplexGeometry.Surface.AlgebraicDimension.Two.SphereBundle
public import ComplexGeometry.Surface.Intersection.PencilFibre
public import ComplexGeometry.Surface.Divisor.Component.ReducedMultiplicityOne
public import ComplexGeometry.Surface.Fibration.Intersection.FibrePowers
public import ComplexGeometry.AnalyticSet.Component.IrreducibleImage

/-!
# An irreducible fibre of a ruling and its canonical degree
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
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

omit [CompactSpace B] [Nontrivial B] in
theorem sphere_fibre_numbers (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) :
    let F := ((line (point b)).pullback h.1)
    F.IsReducedSection (fibreDivisorSection h.1 b) (p ⁻¹' {b}) ∧
    IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) ∧
    F.intersectionNumber d F = 0 ∧
    (canonicalLine E X).intersectionNumber d F = -2 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  have hd : ∀ y, p y = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y) :=
    fun y _ ↦ h.surjective_mfderiv y
  have hr := (isDefiningSection_fibreDivisorSection h.1 b hd).isReduced e
  have hc (c : B) : IsConnected (p ⁻¹' {c}) := by
    obtain ⟨x,hx⟩ := h.2.1 c
    exact ⟨⟨x,hx⟩,h.isPreconnected_fibre _⟩
  have D := isCompactDivisor_of_connected_fibres h.1 b h.1.continuous.isProperMap hc
  have hsq := D.fibre_self_intersection h.1 b d
  rw [D.degree_eq_intersectionNumber] at hsq
  refine ⟨hr,?_,hsq,?_⟩
  · obtain ⟨i,hi,he⟩ := h.rational_fibres b
    rw [← he]
    exact isIrreducibleAnalyticSubset_range hi.holomorphic hi.holomorphic.continuous.isProperMap
  have ha := D.fibre_arithmeticGenus h.1 b d
  rw [D.degree_eq_intersectionNumber,
    arithmeticGenus_fibre_of_one_regularFibre h.1 b h.1.continuous.isProperMap e b hd (hc b)] at ha
  have hg : (regularFibreAtlas e h.1 b hd).genus = 0 := by
    let a := regularFibreAtlas e h.1 b hd
    let := a.chartedSpace
    let := a.isManifold
    let := isConnected_iff_connectedSpace.mp (hc b)
    let := isCompact_iff_compactSpace.mp ((isClosed_singleton (x := b)).preimage h.1.continuous).isCompact
    obtain ⟨u⟩ := h.exists_atlasEquiv a
    exact (curveGenus_eq_zero_iff_sphere _).mpr ⟨u.symm⟩
  rw [hg, Nat.cast_zero,mul_zero,zero_sub] at ha
  exact ha.symm

end ComplexGeometry.IsHolomorphicFibreBundle
