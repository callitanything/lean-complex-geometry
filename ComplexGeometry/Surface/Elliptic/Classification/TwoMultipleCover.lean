module
import ComplexGeometry.Surface.Elliptic.Canonical.TwoPrimitiveFibers
import ComplexGeometry.Fibration.Curve.TwoFiberCover
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CommonTwoFrames
import ComplexGeometry.Surface.AlgebraicDimension.One.ClassVII
import ComplexGeometry.Surface.Elliptic.Equality.SmoothSupportPrimitive
import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity
import ComplexGeometry.Divisor.DefiningSection.Transport
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Elliptic.KodairaDimension.DegreeZero

/-! # A punctured covering for at most two multiple fibers -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open ComplexGeometry.LineCocycle
namespace ComplexGeometry
section TwoPoints
variable {B : Type} [Nontrivial B] (S : Set B) (hS : S.Finite)

/-- Any finite set of at most two points is contained in a pair of distinct points. -/
private theorem finite_set_sub_two_points (hcard : hS.toFinset.card ≤ 2) :
    ∃ a b, a ≠ b ∧ S ⊆ {a,b} := by
  classical
  let t := hS.toFinset
  change t.card ≤ 2 at hcard
  have h0 : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
  rcases h0 with h0 | h1 | h2
  · have ht : t = ∅ := Finset.card_eq_zero.mp h0
    obtain ⟨a⟩ := (inferInstance : Nonempty B)
    obtain ⟨b,hb⟩ := exists_ne a
    refine ⟨a,b,hb.symm,?_⟩
    intro x hx
    have : x ∈ t := by simpa [t] using hx
    simp [ht] at this
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b,hb⟩ := exists_ne a
    refine ⟨a,b,hb.symm,?_⟩
    intro x hx
    have : x ∈ t := by simpa [t] using hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    left
    simpa [ha] using this
  · obtain ⟨a,b,hab,ht⟩ := Finset.card_eq_two.mp h2
    refine ⟨a,b,hab,?_⟩
    intro x hx
    have : x ∈ t := by simpa [t] using hx
    simpa [ht] using this
end TwoPoints

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B] [Nontrivial B]
  {p : X → B} (hVII : IsClassVII E X) (hb : bettiNumber X 2 = 0)
  (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)
  (hcard : (multipleFiberList f.holomorphic f.surjective).length ≤ 2)

include hb hm hcard in
/-- A class VII surface with second Betti number zero has a punctured covering
if it admits a relatively minimal elliptic fibration with at most two multiple fibers. -/
theorem IsClassVII.hasPuncturedCover_of_elliptic_two_multiples :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X := by
  let : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
  let hS := finite_multipleFiberValues f.holomorphic f.surjective
  have hsize : hS.toFinset.card ≤ 2 := by simpa [length_multipleFiberList] using hcard
  obtain ⟨a,b,hab,hsub⟩ := finite_set_sub_two_points _ hS hsize
  have hg := (hVII.elliptic_base_and_smooth_fibers f hm).1
  have hsm := (hVII.elliptic_base_and_smooth_fibers f hm).2 a
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod, hVII.1.dimension])
  have hr : hypersurfaceRegularLocus E (p ⁻¹' {a}) = p ⁻¹' {a} := by
    ext x
    constructor
    · intro hx
      exact hx.1
    · intro hx
      exact (hsm.slice x hx).mem_hypersurfaceRegularLocus e hx
  let L := primitiveFiberLine f.holomorphic f.surjective a
  let K := primitiveFiberLine f.holomorphic f.surjective b
  let s := L.centeredIso.symm.sectionsEquiv (primitiveFiberSection f.holomorphic f.surjective a)
  let t := K.centeredIso.symm.sectionsEquiv (primitiveFiberSection f.holomorphic f.surjective b)
  have hsa (x : X) : s.val x = 0 ↔ p x = a :=
    (L.centeredIso.symm.sectionsEquiv_zero_iff _ x).trans (primitiveFiberSection_zero_iff _ _ _ _)
  have htb (x : X) : t.val x = 0 ↔ p x = b :=
    (K.centeredIso.symm.sectionsEquiv_zero_iff _ x).trans (primitiveFiberSection_zero_iff _ _ _ _)
  have hdef := isDefiningSection_primitiveFiber_of_regularLocus f.holomorphic f.surjective a
    (f.connected a) hr e
  have htrans : IsTransverseSection s := (hdef.map_iso L.centeredIso.symm).transverse
  have htriv0 := f.twoPrimitiveFibers_anticanonical hm hg hVII.irregularity_and_euler.2.2 a b hab hsub
  have htriv : ((canonicalLine E X).tensor (L.centered.tensor K.centered)).IsTrivial := by
    apply (picardClass_eq_one_iff _).mp
    rw [picardClass_tensor, picardClass_tensor, L.centeredIso.picardClass_eq, K.centeredIso.picardClass_eq]
    have h := (picardClass_eq_one_iff _).mpr htriv0
    simpa only [picardClass_tensor] using h
  let k := finBasisOfFinrankEq ℂ E hVII.1.dimension
  obtain ⟨v,U,hU,hu,z,hz,m,hpos,hrep,hperiod,hall⟩ := hVII.exists_two_common_flat_frames (ι := X) hb
  obtain ⟨c₁,c₂,D,Q,hcover,_,_⟩ := hall L.centered K.centered
  have hp : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0 := by
    rw [hrep]
    exact hperiod
  exact D.hasPuncturedCover_of_two_fiber_sections Q hcover k f.holomorphic f.surjective
    (fun c ↦ (f.connected c).isPreconnected) hg a b hab s t hsa htb hsm htrans htriv hpos hu hz hp
end ComplexGeometry
