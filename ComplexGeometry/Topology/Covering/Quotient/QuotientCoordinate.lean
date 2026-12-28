module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Constructions

/-!
# Descending local coordinates to a quotient
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Topology TopologicalSpace

variable {X Q Y : Type*} [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace Y]
  {q : X → Q} (hq : IsQuotientMap q) {U : Opens X}
  (hs : q ⁻¹' (q '' (U : Set X)) = (U : Set X))

include hq hs

theorem continuousOn_of_saturated {g : Q → Y}
    (hg : Continuous (fun u : U ↦ g (q u.val))) :
    ContinuousOn g (q '' (U : Set X)) := by
  have ho := hq.isOpen_preimage.mp (hs.symm ▸ U.isOpen :
    IsOpen (q ⁻¹' (q '' (U : Set X))))
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (hq.restrictPreimage_isOpen ho).continuous_iff.mpr
  change Continuous (fun z : ↥(q ⁻¹' (q '' (U : Set X))) ↦ g (q z.val))
  rw [hs]
  exact hg

/-- An open map on a saturated open set that distinguishes precisely the
quotient classes gives a chart on the image of that open set. -/
theorem exists_quotient_coordinate (x : U) {F : U → Y}
    (hF : Continuous F) (ho : IsOpenMap F)
    (he : ∀ u v : U, q u.val = q v.val ↔ F u = F v) :
    ∃ e : OpenPartialHomeomorph Q Y, e.source = q '' (U : Set X) ∧
      e.target = range F ∧ ∀ u : U, e (q u.val) = F u := by
  let f := fun u : U ↦ q u.val
  have h₁ : FactorsThrough F f := fun {u v} ↦ (he u v).mp
  have h₂ : FactorsThrough f F := fun {u v} ↦ (he u v).mpr
  let g := extend f F (fun _ ↦ F x)
  let r := extend F f (fun _ ↦ f x)
  have hg (u : U) : g (q u.val) = F u := h₁.extend_apply _ u
  have hr (u : U) : r (F u) = q u.val := h₂.extend_apply _ u
  have hc : ContinuousOn g (q '' (U : Set X)) := by
    apply continuousOn_of_saturated hq hs
    rwa [funext hg]
  have hi : ContinuousOn r (range F) := by
    have hqF : IsQuotientMap (rangeFactorization F) :=
      (ho.codRestrict _).isQuotientMap hF.rangeFactorization rangeFactorization_surjective
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply hqF.continuous_iff.mpr
    change Continuous (fun u ↦ r (F u))
    rw [funext hr]
    exact hq.continuous.comp continuous_subtypeVal
  refine ⟨{ toFun := g, invFun := r, source := q '' (U : Set X), target := range F,
            map_source' := ?_, map_target' := ?_, left_inv' := ?_, right_inv' := ?_,
            continuousOn_toFun := hc, continuousOn_invFun := hi,
            open_source := ?_, open_target := ho.isOpen_range },rfl,rfl,hg⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,(hg ⟨y,hy⟩).symm⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨u.val,u.property,(hr u).symm⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (congrArg r (hg ⟨y,hy⟩)).trans (hr ⟨y,hy⟩)
  · rintro _ ⟨u,rfl⟩
    rw [hr,hg]
  · rw [← hq.isOpen_preimage,hs]
    exact U.isOpen

end ComplexGeometry
