module

public import ComplexGeometry.Topology.Covering.Quotient.CoverSlice
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Manifold.UpperHalfPlane.AffineSection
public import ComplexGeometry.Topology.Covering.Deck.CoverBranches

/-!
# Holomorphic sections on the preimage of an embedded submanifold

Functions are defined on the whole covering space for convenience.
Only values over the specified submanifold are used.
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology Manifold ContDiff

namespace ComplexGeometry.CoverBranches

variable {T M G : Type*} [TopologicalSpace T] [TopologicalSpace M]
  [Group G] [MulAction G T] {p : T → M}
  (D : CoverBranches p G) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (S : Set M) [ChartedSpace F S] (ρ : G →* RealUpperAffine) (f : T → ℂ)

abbrev sliceAtlas :=
  liftAtlas F (D.quotient.isCoveringMap.restrictPreimage S).isLocalHomeomorph

theorem sliceManifold [IsManifold 𝓘(ℂ,F) ∞ S] :
    let := D.sliceAtlas F S
    IsManifold 𝓘(ℂ,F) ∞ (p ⁻¹' S) :=
  isManifold_liftAtlas (D.quotient.isCoveringMap.restrictPreimage S).isLocalHomeomorph

theorem sliceLocalDiffeomorph [IsManifold 𝓘(ℂ,F) ∞ S] :
    let := D.sliceAtlas F S
    IsLocalDiffeomorph 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (S.restrictPreimage p) :=
  isLocalDiffeomorph_liftAtlas (D.quotient.isCoveringMap.restrictPreimage S).isLocalHomeomorph

def SectionOn : Prop :=
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  RealUpperAffine.IsSection F ρ (fun z : ↥(p ⁻¹' S) ↦ f z.val)

def UpperOn : Prop :=
  D.SectionOn F S ρ f ∧ ∀ z, p z ∈ S → 0 < (f z).im

variable {D F S ρ f}

theorem SectionOn.equivariant (hf : D.SectionOn F S ρ f) (a : G) {z : T} (hz : p z ∈ S) :
    f (a • z) = (ρ a).act (f z) := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  exact RealUpperAffine.IsSection.equivariant hf a ⟨z,hz⟩

theorem UpperOn.rebase (hf : D.UpperOn F S ρ f) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    D.UpperOn F S ((RealUpperAffine.rebase u v).comp ρ) (fun z ↦ u * f z + v) := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  refine ⟨RealUpperAffine.IsSection.rebase hf.1 _ _,fun z hz ↦ ?_⟩
  simpa using mul_pos hu (hf.2 z hz)

variable [IsManifold 𝓘(ℂ,F) ∞ S]

theorem SectionOn.contMDiffAt_branch (hf : D.SectionOn F S ρ f) {i : M}
    (x : S) (hx : x.val ∈ D.domain i) :
    ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ (fun y : S ↦ f (D.lift i y.val)) x := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  let z : ↥(p ⁻¹' S) := ⟨D.lift i x.val, show p _ ∈ S by rw [D.right i _ hx]; exact x.property⟩
  let q := S.restrictPreimage p
  have he : q z = x := Subtype.ext (D.right i _ hx)
  let e := D.sliceLocalDiffeomorph F S z
  have hz := RealUpperAffine.IsSection.holomorphic hf
  have ha : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ (fun y ↦ f (e.localInverse y).val) (q z) :=
    hz.contMDiffAt.comp (q z) e.contMDiffAt_localInverse
  rw [he] at ha
  apply ha.congr_of_eventuallyEq
  have hL := D.quotient.isCoveringMap.isLocalHomeomorph
  let U := (hL.localInverseAt z.val).target
  have hm : U ∈ 𝓝 z.val :=
    (hL.localInverseAt z.val).open_target.mem_nhds hL.self_mem_localInverseAt_target
  have h₁ : ∀ᶠ y in 𝓝 x, D.lift i y.val ∈ U :=
    ((D.continuous i x.val hx).comp continuous_subtypeVal.continuousAt).preimage_mem_nhds hm
  have h₂ : ∀ᶠ y in 𝓝 x, (e.localInverse y).val ∈ U := by
    rw [← he]
    apply (continuous_subtypeVal.continuousAt.comp e.contMDiffAt_localInverse.continuousAt).preimage_mem_nhds
    rw [comp_apply, e.localInverse_left_inv e.localInverse_mem_target]
    exact hm
  have h₃ : x ∈ e.localInverse.source := he ▸ e.localInverse_mem_source
  filter_upwards [h₁,h₂, e.localInverse.open_source.mem_nhds h₃,
    continuous_subtypeVal.continuousAt.preimage_mem_nhds ((D.domain i).isOpen.mem_nhds hx)]
    with y hy hy' ht hi
  apply congrArg f
  exact hL.injOn_localInverseAt_target hy hy' ((D.right i _ hi).trans
    (congrArg Subtype.val (e.localInverse_right_inv ht)).symm)

end ComplexGeometry.CoverBranches
