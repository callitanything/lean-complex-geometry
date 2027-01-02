module
import ComplexGeometry.Fibration.Curve.GenusZeroRealPeriod
import ComplexGeometry.LineBundle.Section.Power.HolomorphicCover
import ComplexGeometry.LineBundle.Section.Power.FlatPairNorm
public import ComplexGeometry.LineBundle.Section.Power.FlatPeriodWedge
import ComplexGeometry.Manifold.Embedding.SliceAtlas
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.LineBundle.Section.Power.IntegralFlatFrames
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection

/-! # Punctured coverings from two sections on fibers over a genus-zero curve -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module Topology
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open ComplexGeometry.LineCocycle
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (k : Basis (Fin 2) ℂ E)
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ b, IsPreconnected (p ⁻¹' {b})) (hg : curveGenus B = 0)
  (a b : B) (hab : a ≠ b) (s : L.sections) (t : K.sections)
  (hsa : ∀ x, s.val x = 0 ↔ p x = a) (htb : ∀ x, t.val x = 0 ↔ p x = b)
  (hsm : IsSmoothHypersurface ℂ E (p ⁻¹' {a})) (htrans : IsTransverseSection s)
  (htriv : ((canonicalLine E X).tensor (L.tensor K)).IsTrivial)

include D Q hcover hp hs hc hg hab hsa htb hsm htrans htriv in
/-- Construct a punctured covering from flat frames and line bundle sections
whose zero sets are distinct fibers. -/
theorem hasPuncturedCover_of_two_fiber_sections (hm : 0 < m) (hu : iSup U = ⊤)
    (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0) :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_eq_card_basis k]; simp)
    HasPuncturedCover E X := by
  let : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_eq_card_basis k]; simp)
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  obtain ⟨x,hx⟩ := hs a
  obtain ⟨y,hy⟩ := hs b
  have hsx : s.val x = 0 := (hsa x).mpr hx
  have hty : t.val y = 0 := (htb y).mpr hy
  have htx : t.val x ≠ 0 := by
    intro h
    exact hab (hx.symm.trans ((htb x).mp h))
  have hsy : s.val y ≠ 0 := by
    intro h
    exact hab (((hsa y).mp h).symm.trans hy)
  have hsne : s ≠ 0 := by
    intro h
    exact hsy (congrFun (congrArg Subtype.val h) y)
  have htne : t ≠ 0 := by
    intro h
    exact htx (congrFun (congrArg Subtype.val h) x)
  have hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0 := by
    intro x
    by_contra h
    push Not at h
    exact hab (((hsa x).mp h.1).symm.trans ((htb x).mp h.2))
  have hside := D.norm_multipliers_same_side Q hcover hm s t hsne htne x y hsx hty
  let Z : Set X := p ⁻¹' {a}
  let := hsm.embeddedAtlas.chartedSpace
  let := hsm.embeddedAtlas.isManifold
  have hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (Subtype.val : Z → X) := hsm.embeddedAtlas.contMDiff_val
  have hn : ‖Q.multiplier‖ ≠ 1 := Q.norm_multiplier_ne_one_of_section_zero hm t x y htx hty
  have hr := genusZero_integralPeriod_realRestriction_ne_zero hp hs hc hg _ hperiod a
  rw [BaseMap.pullConstant_coeff] at hr
  have hwne : D.globalWedge Q hcover k s t ≠ 0 := by
    apply D.globalWedge_ne_zero_of_restricted_period Q hcover k s t Subtype.val hj hm hu hz htrans
      (fun b ↦ (hsa b).mpr b.property) (fun b ↦ hdisj b |>.resolve_left (fun h ↦ h ((hsa b).mpr b.property))) hn
    exact hr
  obtain ⟨w,hw⟩ : ∃ x, (D.globalWedge Q hcover k s t).val x ≠ 0 := by
    by_contra h
    apply hwne
    apply Subtype.ext
    funext x
    by_contra hx
    exact h ⟨x,hx⟩
  have hw' := D.globalWedge_ne_zero_everywhere Q hcover k s t htriv w hw
  have hp' := D.exists_puncturedPlane_holomorphic_cover Q hcover s t hdisj hm hside k hw'
  exact hasPuncturedCover_of_puncturedPlane k hp'
end ComplexGeometry.LineCocycle.IntegralFlatFrames
