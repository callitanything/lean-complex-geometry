module

import ComplexGeometry.Sheaf.Open.Restriction.OpenCohomologyGerm
import ComplexGeometry.Manifold.Chart.ChartCovers
public import Oka.StalkFiniteness
public import ComplexGeometry.Sheaf.Support.DiscreteStalks
import ComplexGeometry.Sheaf.Function.HolomorphicAtlas
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Finite dimension of an isolated stalk without global hypotheses on the support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module
open Oka Oka.Transfer Oka.Grauert Oka.Grauert.Serre Oka.Stein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {U : Opens M} {x : M}

open Oka.Grauert.AtPoint

private theorem isolated_of_stalk (h : ∀ y ∈ U, y ≠ x → Subsingleton (moduleStalk A y)) :
    isolated (B := holomorphicFunctions E M) A x U := by
  intro W i hw s
  apply eq_of_moduleGerm_eq
  intro y hy
  exact (h y (i hy) (fun e ↦ hw (e ▸ hy))).elim _ _

variable [T2Space M]

private theorem compactSupport_open_of_stalk (hx : x ∈ U)
    (h : ∀ y ∈ U, y ≠ x → Subsingleton (moduleStalk A y)) :
    IsCompact (moduleSupport (Open.restrict U A)) := by
  apply (isCompact_singleton (x := (⟨x,hx⟩ : U))).of_isClosed_subset (support_closed _)
  intro y hy
  apply Subtype.ext
  by_contra hn
  have hs := support_restrict A U hy
  let W : Opens M := U ⊓ ⟨{x}ᶜ,isClosed_singleton.isOpen_compl⟩
  exact hs ⟨W,⟨y.property,hn⟩,fun {_} i ↦
    isolated_of_stalk h _ (i.trans inf_le_left) (fun hz ↦ (i hz).2 rfl)⟩

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem IsCoherent.finiteDimensional_moduleStalk_of_isolated (hA : IsCoherent A)
    (hx : x ∈ U) (h : ∀ y ∈ U, y ≠ x → Subsingleton (moduleStalk A y)) :
    FiniteDimensional ℂ (moduleStalk A x) := by
  obtain ⟨V,i,hv,hsc⟩ := exists_secondCountable_open E hx
  let := ChartedSpace.locallyCompactSpace E M
  let : LocallyCompactSpace V := V.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let a := Locality.sub_atlas (holomorphicFunctions_atlas E M) V
  let g : Sec (Open.restrict V A) ⊤ →+ moduleStalk A x :=
    (moduleGerm A (Open.up_top V hv)).comp (Open.sec V A ⊤).toAddMonoidHom
  have ht := compactSupport_open_of_stalk (A := A) hv (fun y hy ↦ h y (i hy))
  apply finiteDimensional_of_section_quotient a (F := Open.restrict V A)
    (Open.coherent V hA) ht g
  · intro z v
    have hs := open_scalar_eq a z
    change a.scalars z = _ at hs
    rw [hs]
    exact moduleGerm_scalarEnd (A := A) (Open.up_top V hv) z (Open.sec V A ⊤ v)
  · intro v
    obtain ⟨s,hs⟩ := germ_global (isolated_of_stalk h) hx v
    let t := rst A (show Open.up V ⊤ ≤ ⊤ from le_top) s
    exact ⟨(Open.sec V A ⊤).symm t,(moduleGerm_res (A := A) le_top (Open.up_top V hv) s).trans hs⟩

theorem IsCoherent.finiteDimensional_moduleStalk_of_discrete (hA : IsCoherent A)
    (h : HasDiscreteStalkSupport A) (x : M) : FiniteDimensional ℂ (moduleStalk A x) := by
  obtain ⟨V,hv,ht⟩ := h x
  exact hA.finiteDimensional_moduleStalk_of_isolated hv ht

end ComplexGeometry
