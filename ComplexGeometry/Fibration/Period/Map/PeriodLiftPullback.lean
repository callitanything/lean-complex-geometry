module

import ComplexGeometry.Sheaf.Period.Exponential.TransitionPullback
import ComplexGeometry.Topology.Lattice.DiscretePeriod
public import ANNS.ChapterII.CechBaseSingular
public import ANNS.ChapterII.TransitionEdges

/-!
# Comparing two systems of local lifts modulo the same discrete subgroup
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII

namespace ComplexGeometry

variable {X Y : TopCat.{0}} {P : Type} [AddCommGroup P] {L : Submodule ℤ ℂ}
  [DiscreteTopology L] {U : X → Opens X} {V : Y → Opens Y}
  (k : P →+ ℂ) (f : Y ⟶ X)

set_option backward.isDefEq.respectTransparency false in
theorem pullConstant_eq_of_period_lifts
    (hinj : Function.Injective k) (hk : ∀ z ∈ L, ∃ a, k a = z)
    (hU : ∀ i, i ∈ U i) (hu : iSup U = ⊤) (hV : ∀ i, i ∈ V i) (hv : iSup V = ⊤)
    (z : A (GX X P) U 1) (t : A (GX Y P) V 1)
    (hz : d (GX X P) U 1 z = 0) (ht : d (GX Y P) V 1 t = 0)
    (u : ∀ i, U i → ℂ) (v : ∀ i, V i → ℂ)
    (hcu : ∀ i, Continuous (u i)) (hcv : ∀ i, Continuous (v i))
    (huv : ∀ (i y : Y) (hi : f y ∈ U (f i)) (hj : y ∈ V i),
      u (f i) ⟨f y, hi⟩ - v i ⟨y, hj⟩ ∈ L)
    (hu' : ∀ (i j x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      k (Transition.value z i j x) = u j ⟨x, hj⟩ - u i ⟨x, hi⟩)
    (hv' : ∀ (i j y : Y) (hi : y ∈ V i) (hj : y ∈ V j),
      k (Transition.value t i j y) = v j ⟨y, hj⟩ - v i ⟨y, hi⟩) :
    BaseMap.pullConstant f P 1 (kappa (GX X P) 1 hu (cl z hz)) =
      kappa (GX Y P) 1 hv (cl t ht) := by
  classical
  let W : Y → Opens Y := fun i ↦ BaseMap.pre f (U (f i)) ⊓ V i
  have hw (i : Y) : i ∈ W i := ⟨hU (f i), hV i⟩
  have hW : iSup W = ⊤ := top_unique (fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hw y⟩)
  let r : Refinement (BaseMap.family f U) W := ⟨fun i ↦ f i, fun _ ↦ inf_le_left⟩
  let s : Refinement V W := ⟨id, fun _ ↦ inf_le_right⟩
  let c (i : Y) (y : W i) : ℂ :=
    u (f i) ⟨f y.val, y.property.1⟩ - v i ⟨y.val, y.property.2⟩
  have hcont (i : Y) : Continuous (c i) := by
    apply Continuous.sub
    · exact (hcu (f i)).comp ((f.hom.continuous.comp continuous_subtypeVal).subtype_mk _)
    · exact (hcv i).comp (continuous_subtypeVal.subtype_mk _)
  have hc (i : Y) (y : W i) : c i y ∈ L := huv i y.val y.property.1 y.property.2
  choose g hg he using fun i : Y ↦ exists_locallyConstant_period k hk (hcont i) (hc i)
  apply pullConstant_eq_of_transition f hu hv hW r s z t hz ht g hg
  intro i j y hi hj
  apply hinj
  change k (g j ⟨y, hj⟩ - g i ⟨y, hi⟩) =
    k (Transition.value z (f i) (f j) (f y) - Transition.value t i j y)
  rw [map_sub, he j ⟨y, hj⟩, he i ⟨y, hi⟩, map_sub,
    hu' (f i) (f j) (f y) hi.1 hj.1, hv' i j y hi.2 hj.2]
  dsimp only [c]
  abel

end ComplexGeometry
