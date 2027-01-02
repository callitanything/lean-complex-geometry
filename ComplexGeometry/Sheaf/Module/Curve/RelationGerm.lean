module

import ComplexGeometry.Sheaf.Module.Curve.RelationDivision
public import ComplexGeometry.Sheaf.Module.Local.GeneratorRelations
public import ComplexGeometry.Sheaf.Support.PointSupport

/-!
# Relations among minimal generators vanish as germs
-/

public section

open Filter Function Set TopologicalSpace IsManifold CategoryTheory
open Oka.Transfer Oka.Stein.Thickening
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ∞ X] [T2Space X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

/-- A single neighborhood works for all coefficients of the relation. -/
theorem MinimalAt.relation_zero_near (hm : MinimalAt s x)
    (h : HasNoPointSections N) (e : V ≤ U) (hx : x ∈ V)
    {f : I → HolomorphicFunction ℂ V} (hf : IsRelation s e f) :
    ∃ (W : Opens X) (k : W ≤ V), x ∈ W ∧
      ∀ i, holomorphicRestrict k (f i) = 0 := by
  classical
  let C : Opens X := ⟨(chartAt ℂ x).source, (chartAt ℂ x).open_source⟩
  let D : Opens X := V ⊓ C
  have hD : x ∈ D := ⟨hx, mem_chart_source ℂ x⟩
  have hDV : D ≤ V := inf_le_left
  obtain ⟨t, ht, _⟩ := exists_singleParameter_on hD (show (D : Set X) ⊆
    (chartAt ℂ x).source from inf_le_right)
  have hrel := hf.restrict hDV
  have hz : ∀ i : I, ∀ᶠ y : D in 𝓝 (⟨x, hD⟩ : D),
      holomorphicRestrict hDV (f i) y = 0 := by
    intro i
    exact curveOrderAt_eq_top.mp (hm.order_relation_eq_top h (hDV.trans e) hD ht hrel i)
  have hall : ∀ᶠ y : D in 𝓝 (⟨x, hD⟩ : D),
      ∀ i, holomorphicRestrict hDV (f i) y = 0 :=
    Filter.eventually_all.mpr hz
  obtain ⟨A, hA, hAo, hxA⟩ := mem_nhds_iff.mp hall
  let W : Opens X := ⟨Subtype.val '' A, D.isOpen.isOpenMap_subtypeVal A hAo⟩
  have hWD : W ≤ D := by
    rintro y ⟨z, hz, rfl⟩
    exact z.property
  have hxW : x ∈ W := ⟨⟨x, hD⟩, hxA, rfl⟩
  refine ⟨W, hWD.trans hDV, hxW, ?_⟩
  intro i
  ext y
  obtain ⟨z, hz, he⟩ := y.property
  have hh := hA hz i
  change f i ⟨z.val, hDV z.property⟩ = 0 at hh
  change f i ⟨y.val, (hWD.trans hDV) y.property⟩ = 0
  simpa only [← he] using hh

end HolomorphicModule

end ComplexGeometry
