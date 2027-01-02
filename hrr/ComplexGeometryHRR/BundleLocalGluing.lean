module

public import ComplexGeometryHRR.MetricBundleAgreement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.BundlePullback

@[expose] public section

/-! A fiberwise bundle map is continuous when it agrees on an open cover
with continuous maps of the corresponding pullback bundles. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger.ComplexBundle Bundle
open scoped Bundle Topology

variable {X : Type} [TopologicalSpace X] {E F : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
  [IsFiniteRank E] [IsFiniteRank F] {ι : Type} (U : ι → TopologicalSpace.Opens X)

omit [IsFiniteRank F] in
/-- Continuity can be checked on the actual pullbacks to an open cover. -/
theorem continuous_of_pullback_cover (hU : ∀ x, ∃ i, x ∈ U i)
    (q : ∀ x, E x →ₗ[ℂ] F x)
    (l : ∀ i, Hom ((Subtype.val : U i → X) *ᵖ E) ((Subtype.val : U i → X) *ᵖ F))
    (hq : ∀ i (x : U i), (l i).linearMap x = q x.val) :
    Continuous (fun z : TotalSpace Unit E ↦ (⟨z.proj, q z.proj z.snd⟩ : TotalSpace Unit F)) := by
  apply continuous_of_cover_nhds (s := fun i ↦ (π Unit E) ⁻¹' (U i : Set X))
  · intro z
    obtain ⟨i, hi⟩ := hU z.proj
    exact ⟨i, ((U i).isOpen.preimage (continuous_proj (E := E))).mem_nhds hi⟩
  · intro i
    rw [continuousOn_iff_continuous_domRestrict]
    let W := (π Unit E) ⁻¹' (U i : Set X)
    let f : C(U i, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    let lift (z : W) : TotalSpace Unit ((f : U i → X) *ᵖ E) :=
      ⟨⟨z.val.proj, z.property⟩, z.val.snd⟩
    have hlift : Continuous lift := by
      rw [(inducing_pullbackTotalSpaceEmbedding Unit E f).continuous_iff]
      exact (((continuous_proj (E := E)).comp continuous_subtypeVal).subtype_mk _).prodMk
        continuous_subtypeVal
    have hc := (Pullback.continuous_lift Unit F f).comp ((l i).continuous_total.comp hlift)
    apply hc.congr
    intro z
    change (⟨z.val.proj, (l i).linearMap ⟨z.val.proj, z.property⟩ z.val.snd⟩ : TotalSpace Unit F) =
      ⟨z.val.proj, q z.val.proj z.val.snd⟩
    rw [hq]
    rfl
