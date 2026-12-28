module

public import ComplexGeometry.LineBundle.Morphism.HomAction
public import ComplexGeometry.Fibration.Tube.Filling.TubeFrame

/-!
# Checking a direct image comparison on a basis

A map of line bundles need not be an isomorphism upstairs. It is
enough that the maps on sections are bijective over arbitrarily
small neighbourhoods in the base.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {κ : Type*} {K : LineCocycle E M κ}
  {B : Type*} [TopologicalSpace B] {p : M → B} (hp : Continuous p)
  (a : L.Hom K)

theorem Hom.injective_mapOn_tube_of_locally (U : Opens B)
    (h : ∀ b ∈ U, ∃ V : Opens B, b ∈ V ∧ V ≤ U ∧
      Injective (a.mapOn (fibreTube hp V))) :
    Injective (a.mapOn (fibreTube hp U)) := by
  intro s t he
  apply Subtype.ext
  funext x
  obtain ⟨V, hx, hVU, hinj⟩ := h (p x.val) x.property
  let z : fibreTube hp V := ⟨x.val, hx⟩
  have hh : a.mapOn (fibreTube hp V) (L.restrictSections (fibreTube_mono hp hVU) s) =
      a.mapOn (fibreTube hp V) (L.restrictSections (fibreTube_mono hp hVU) t) := by
    rw [← a.restrict_mapOn, ← a.restrict_mapOn, he]
  have hs := hinj hh
  exact congrFun (congrArg Subtype.val hs) z

theorem Hom.bijective_mapOn_tube_of_basis
    (h : ∀ (W : Opens B) (b : B), b ∈ W → ∃ V : Opens B, b ∈ V ∧ V ≤ W ∧
      Bijective (a.mapOn (fibreTube hp V))) (U : Opens B) :
    Bijective (a.mapOn (fibreTube hp U)) := by
  classical
  have hinj (W : Opens B) : Injective (a.mapOn (fibreTube hp W)) := by
    apply a.injective_mapOn_tube_of_locally hp W
    intro b hb
    obtain ⟨V, hbV, hVW, hV⟩ := h W b hb
    exact ⟨V, hbV, hVW, hV.injective⟩
  refine ⟨hinj U, ?_⟩
  intro s
  have hlocal (x : fibreTube hp U) : ∃ (V : Opens B) (_ : p x.val ∈ V) (hVU : V ≤ U)
      (t : L.sectionsOn (fibreTube hp V)),
      a.mapOn (fibreTube hp V) t = K.restrictSections (fibreTube_mono hp hVU) s := by
    obtain ⟨V, hx, hVU, hV⟩ := h U (p x.val) x.property
    obtain ⟨t, ht⟩ := hV.surjective (K.restrictSections (fibreTube_mono hp hVU) s)
    exact ⟨V, hx, hVU, t, ht⟩
  choose V hx hVU t ht using hlocal
  have hcompat (x y : fibreTube hp U) :
      L.restrictSections (fibreTube_mono hp (inf_le_left : V x ⊓ V y ≤ V x)) (t x) =
      L.restrictSections (fibreTube_mono hp (inf_le_right : V x ⊓ V y ≤ V y)) (t y) := by
    apply hinj (V x ⊓ V y)
    rw [← a.restrict_mapOn, ← a.restrict_mapOn, ht x, ht y]
    apply Subtype.ext
    rfl
  let f : fibreTube hp U → ℂ := fun x ↦ (t x).val ⟨x.val, hx x⟩
  have hf : f ∈ L.sectionsOn (fibreTube hp U) := by
    apply L.mem_sectionsOn_of_locally
    intro x
    refine ⟨fibreTube hp (V x), hx x, fibreTube_mono hp (hVU x), ?_⟩
    have he : f ∘ Opens.inclusion (fibreTube_mono hp (hVU x)) = (t x).val := by
      funext y
      let z : fibreTube hp U := Opens.inclusion (fibreTube_mono hp (hVU x)) y
      have hz : p y.val ∈ V z ⊓ V x := ⟨hx z, y.property⟩
      have hh := congrFun (congrArg Subtype.val (hcompat z x)) ⟨y.val, hz⟩
      exact hh
    rw [he]
    exact (t x).property
  refine ⟨⟨f, hf⟩, ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val (ht x)) ⟨x.val, hx x⟩
  exact hh

end ComplexGeometry.LineCocycle
