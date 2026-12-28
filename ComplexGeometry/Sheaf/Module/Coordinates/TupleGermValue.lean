module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleValue
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermEvaluation

/-!
# Evaluating an ordered family by the values of a local frame
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W Z : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

variable {G : Type} [AddCommGroup G] [Module ℂ G] (e : DirectImage.GermEvaluation N x G)
  (he : ∀ {D : Opens X} (hx : x ∈ D) (f : HolomorphicFunction E D) (t : onOpen N D),
    e.app hx (f • t) = f ⟨x, hx⟩ • e.app hx t)

include he

set_option backward.isDefEq.respectTransparency false in
theorem IsFreeTuple.germ_eq_linearCombination (h : IsFreeTuple s)
    (hu : x ∈ U) (hv : x ∈ V) (t : onOpen N V) :
    e.app hv t =
      Fintype.linearCombination ℂ (fun i ↦ e.app hu (s i)) (h.value t x) := by
  classical
  let T : Opens X := V ⊓ U
  have hx : x ∈ T := ⟨hv, hu⟩
  rw [Fintype.linearCombination_apply, ← e.res (inf_le_left : T ≤ V) hx t]
  change e.app hx (HolomorphicModule.restrict N (inf_le_left : T ≤ V) t) = _
  rw [← h.sum_coeff (inf_le_right : T ≤ U) (HolomorphicModule.restrict N inf_le_left t), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he, ← h.value_eq t inf_le_left inf_le_right hx i]
  congr 1
  exact e.res (inf_le_right : T ≤ U) hx (s i)

theorem IsFreeTuple.linearIndependent_of_germ (h : IsFreeTuple s)
    (hu : x ∈ U) (hv : x ∈ V) {J : Type} {t : J → onOpen N V}
    (ht : LinearIndependent ℂ (fun j ↦ e.app hv (t j))) :
    LinearIndependent ℂ (fun j ↦ h.value (t j) x) := by
  let L := Fintype.linearCombination ℂ (fun i ↦ e.app hu (s i))
  apply LinearIndependent.of_comp L
  simpa only [L, Function.comp_def, ← h.germ_eq_linearCombination e he hu hv] using ht

theorem IsFreeTuple.linearIndependent_germ_iff (h : IsFreeTuple s)
    (hu : x ∈ U) (hv : x ∈ V) (hs : LinearIndependent ℂ (fun i ↦ e.app hu (s i)))
    {J : Type} (t : J → onOpen N V) :
    LinearIndependent ℂ (fun j ↦ e.app hv (t j)) ↔
      LinearIndependent ℂ (fun j ↦ h.value (t j) x) := by
  constructor
  · exact h.linearIndependent_of_germ e he hu hv
  · intro ht
    let L := Fintype.linearCombination ℂ (fun i ↦ e.app hu (s i))
    have hi : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hs.fintypeLinearCombination_injective
    have hh := ht.map' L hi
    simpa only [L, Function.comp_def, ← h.germ_eq_linearCombination e he hu hv] using hh

end HolomorphicModule

end ComplexGeometry
