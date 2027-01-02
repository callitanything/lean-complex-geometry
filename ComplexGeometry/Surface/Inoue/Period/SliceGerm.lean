module

public import ComplexGeometry.Surface.Inoue.Family.Germ
public import ComplexGeometry.Manifold.Immersion.AffineSlice
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Manifold.Covering.UniversalComparison
import ComplexGeometry.Surface.Inoue.Period.UpperSection
import ComplexGeometry.Topology.Covering.Quotient.QuotientMarking

/-!
# Horizontal germs obtained from a covering over an embedded surface
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Manifold Topology ContDiff

namespace ComplexGeometry

open RealUpperAffine

namespace CoverBranches

variable {T M G F : Type*} [TopologicalSpace T] [TopologicalSpace M]
  [Group G] [MulAction G T] {p : T → M} {D : CoverBranches p G}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {S : Set M} [ChartedSpace F S]
  [IsManifold 𝓘(ℂ,F) ∞ S] [SimplyConnectedSpace (p ⁻¹' S)]
  {ρ : G →* RealUpperAffine} {w : T → ℂ}

theorem UpperOn.isInoueGerm (hw : D.UpperOn F S ρ w) (ht : HasTranslation ρ)
    {i : M} {x : S} (hi : x.val ∈ D.domain i) :
    IsInoueGerm F (fun y : S ↦ w (D.lift i y.val)) x := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  let := ChartedSpace.locallyPathConnectedSpace F ↥(p ⁻¹' S)
  let := ChartedSpace.locallyPathConnectedSpace (ℂ × ℂ) InouePlane
  intro H q hH hq hd z hz
  let r := S.restrictPreimage p
  have hr := isQuotientCoveringMap_restrict D.quotient S
  let t : ↥(p ⁻¹' S) := ⟨D.lift i x.val, show p _ ∈ S by rw [D.right _ _ hi]; exact x.property⟩
  have he : q z = r t := hz.trans (Subtype.ext (D.right _ _ hi).symm)
  obtain ⟨e,⟨het,her⟩,_⟩ := existsUnique_universal_diffeomorph hq.isCoveringMap hr.isCoveringMap
    hd (D.sliceLocalDiffeomorph F S) he
  obtain ⟨j,hj⟩ := exists_action_equiv_of_conjugacy hq hr (Homeomorph.refl _) e.toHomeomorph her
  let σ := ρ.comp j.toMonoidHom
  have hs : HasTranslation σ := by
    obtain ⟨g,hg,hg'⟩ := ht
    exact ⟨j.symm g,by simp [σ,hg,hg']⟩
  have hu : IsUpperSection (ℂ × ℂ) σ (fun y ↦ w (e y).val) := by
    refine ⟨⟨(IsSection.holomorphic hw.1).comp e.contMDiff,fun a y ↦ ?_⟩,
      fun y ↦ hw.2 _ (e y).property⟩
    rw [show e (a • y) = j a • e y from hj a y]
    exact hw.1.equivariant (j a) (e y).property
  obtain ⟨u,v,hpos,hform,_⟩ := InouePlane.form_of_upperSection hH hs hu
  refine ⟨⟨u,v,hpos⟩,?_⟩
  have hl : ∀ y, p (e y).val = (q y).val :=
    fun y ↦ congrArg Subtype.val (congrFun her y)
  have hm : p (e z).val ∈ D.domain i := by rwa [hl,hz]
  have h1 : D.coord i (e z).val = 1 := by
    apply D.coord_eq hm
    rw [one_smul,hl,hz,het]
  have hc := continuous_subtypeVal.comp e.continuous
  filter_upwards [hc.continuousAt.eventually (D.eventually_coord hm),
    (D.quotient.continuous.comp hc).continuousAt.preimage_mem_nhds
      ((D.domain i).isOpen.mem_nhds hm)] with y hy hy'
  have h := D.coord_smul (z := (e y).val) hy'
  rw [show D.coord i (e y).val = 1 from hy.trans h1, one_smul,hl] at h
  rw [h]
  exact hform y

end CoverBranches

end ComplexGeometry
