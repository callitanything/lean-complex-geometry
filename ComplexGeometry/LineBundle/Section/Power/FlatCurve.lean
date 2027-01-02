module
public import ComplexGeometry.LineBundle.Section.Power.FlatJacobian
import ComplexGeometry.LineBundle.Section.Jacobian.RatioDifferential
import ComplexGeometry.LineBundle.Morphism.CompositionDifferential
public import ComplexGeometry.Manifold.OneForm.Holomorphic.WedgeCurve
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
import ComplexGeometry.Manifold.Open.OpenDifferential

/-! # A flat coefficient at a transverse zero -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*}
  {L : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (s : L.sections)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- At a transverse zero, the coefficient in a nonvanishing frame has
nonzero differential. -/
theorem coefficient_differential_ne_zero (htrans : IsTransverseSection s)
    (i : X) (x : D.cover i) (hz : s.val x.val = 0) :
    modelDifferential E ℂ (D.coefficient s i) x ≠ 0 := by
  let L' := L.restrict (D.cover i)
  let s' := L.toOpen (D.cover i) s
  have hs : sectionDifferential s' x = sectionDifferential s x.val := by
    ext v
    change sectionDifferential (L.pullbackSections (contMDiff_subtypeVal (U := D.cover i)) s) x v = _
    rw [sectionDifferential_pullback, modelDifferential_openVal]
    rfl
  have hs_ne : sectionDifferential s x.val ≠ 0 := by
    intro he
    obtain ⟨v,hv⟩ := htrans x.val hz 1
    rw [he] at hv
    exact one_ne_zero hv.symm
  have hr := sectionDifferential_ratio_frame (D.frame i) s' (D.frame_ne_zero i x)
  have hr' : sectionDifferential s' x = (D.frame i).val x • modelDifferential E ℂ (D.coefficient s i) x := by
    have he : D.coefficient s i = fun y ↦ s.val y.val / (D.frame i).val y := rfl
    rw [he]
    simpa [s', hz] using hr
  intro he
  apply hs_ne
  rw [← hs,hr',he,smul_zero]

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {κ : Type*} {K : LineCocycle E X κ} (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (k : Basis (Fin 2) ℂ E) (t : K.sections)

/-- If the global wedge vanishes on a curve contained in the transverse zero
set of the first section, the second coefficient is locally constant along it. -/
theorem second_coefficient_locallyConstant_on_curve (htrans : IsTransverseSection s)
    (i : X) (j : B → D.cover i) (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j)
    (hzero : ∀ b, s.val (j b).val = 0)
    (hwedge : ∀ b, (D.globalWedge Q hcover k s t).val (j b).val = 0) :
    IsLocallyConstant (fun b ↦
      (Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).coefficient t i (j b)) := by
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  apply locallyConstant_restriction_of_wedge k hj (D.coefficient_contMDiff s i)
    (Q'.coefficient_contMDiff t i)
  · intro b
    exact (D.coefficient_eq_zero_iff s i (j b)).mpr (hzero b)
  · intro b
    exact D.coefficient_differential_ne_zero s htrans i (j b) (hzero b)
  · intro b
    have hw := hwedge b
    rw [D.globalWedge_apply Q hcover k s t i (j b),D.localWedge_apply Q hcover k s t i (j b)] at hw
    exact (mul_eq_zero.mp hw).resolve_right
      (mul_ne_zero (D.frame_ne_zero i (j b)) (Q'.frame_ne_zero i (j b)))

end ComplexGeometry.LineCocycle.IntegralFlatFrames
