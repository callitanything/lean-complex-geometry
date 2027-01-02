module

import ComplexGeometry.Sheaf.Module.Rank.IndependentSection
import ComplexGeometry.Manifold.Germ.ParameterCancellation
import ComplexGeometry.Sheaf.Stalk.StalkExact
public import ComplexGeometry.Sheaf.Support.PointSupport
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
public import ComplexGeometry.Curve.Germ.CurveGermParameter
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction

/-!
# Eliminating sections supported at a point using parameter cancellation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite holomorphicGerms Oka.Transfer
open scoped moduleStalk

namespace HolomorphicModule

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}
  {U V : Opens B} {b : B}

theorem hasNoPointSections_of_injective_parameter [T1Space B] (hc : IsCoherent N)
    (h : ∀ b, Injective (fun v : moduleStalk N b ↦ parameter b • v)) :
    HasNoPointSections N := by
  intro b s hs
  let D : Opens B := ⟨{b}ᶜ,isOpen_compl_singleton⟩
  have hd : b ∉ D := by simp [D]
  apply eq_of_moduleGerm_eq
  intro x hx
  refine Eq.trans ?_ (map_zero (moduleGerm N hx)).symm
  by_cases hxb : x = b
  · subst x
    by_contra hn
    have ha (u : holomorphicGerms ℂ b) (he : u • moduleGerm N hx s = 0) : u = 0 := by
      by_contra hu
      exact hn (injective_smul_of_parameter (h b) hu (he.trans (smul_zero u).symm))
    obtain ⟨W,k,hw,hi⟩ := independent_single_near hc hx s ha
    let T := W ⊓ D
    have ht : T ≤ W := inf_le_left
    have hz : restrict N ht (restrict N k s) = 0 := by
      rw [restrict_restrict]
      exact hs T fun hb ↦ hd hb.2
    have hr : IsRelation (fun _ : Unit ↦ restrict N k s) ht
        (fun _ ↦ (1 : HolomorphicFunction ℂ T)) := by
      change ∑ _ : Unit, (1 : HolomorphicFunction ℂ T) • restrict N ht (restrict N k s) = 0
      simp [hz]
    have he := hi ht hr ()
    let : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
    obtain ⟨y,hy⟩ := Filter.nonempty_of_mem (show (T : Set B) ∈ 𝓝[≠] b from
      inter_mem (mem_nhdsWithin_of_mem_nhds (W.isOpen.mem_nhds hw)) self_mem_nhdsWithin)
    exact one_ne_zero (α := ℂ) (congrArg (fun f : HolomorphicFunction ℂ T ↦ f ⟨y,hy⟩) he)
  · have hxD : x ∈ D := hxb
    rw [← moduleGerm_res (show D ≤ ⊤ from le_top) hxD s]
    exact (congrArg (moduleGerm N hxD) (hs D hd)).trans (map_zero _)

end HolomorphicModule

end ComplexGeometry
