module

import ComplexGeometry.Surface.OneForm.DeRham.TopPrimitive
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Exterior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Local preimages of holomorphic top forms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}
  [FiniteDimensional ℂ E] (e : Basis (Fin 2) ℂ E)

theorem regular_top (s : (canonicalLine E X).sectionsOn U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞
      (fun z ↦ transition E z x z * representative s.val z) y := by
  have hi := ((canonicalLine E X).restrict U).mem_sections_iff.mp s.property x
  filter_upwards [U.isOpen.eventually_mem hx,
    (chartAt E x).open_source.eventually_mem (mem_chart_source E x)] with y hy hy'
  let p : U := ⟨y,hy⟩
  have hp : p ∈ ((canonicalLine E X).restrict U).domain x := hy'
  have hh := (hi p hp).contMDiffAt
    ((((canonicalLine E X).restrict U).domain x).isOpen.mem_nhds hp)
  apply (contMDiffAt_subtype_iff (x := p)).mp
  apply hh.congr_of_eventuallyEq
  filter_upwards with z
  rw [representative_apply _ z.property]
  rfl

theorem exists_exteriorSection (s : (canonicalLine E X).sectionsOn U) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧
      ∃ r : sections E V, exteriorSection e r = (canonicalLine E X).restrictSections i s := by
  obtain ⟨α,hα⟩ := exists_local_top_primitive e (regular_top s hx)
  obtain ⟨W,hW,ho,hxW⟩ := mem_nhds_iff.mp (hα.and (U.isOpen.eventually_mem hx))
  let V : Opens X := ⟨W,ho⟩
  have i : V ≤ U := fun _ hy ↦ (hW hy).2
  have he (y : X) (hy : y ∈ V) :
      representative (fun z : V ↦ α z.val) =ᶠ[𝓝 y] α := by
    filter_upwards [V.isOpen.eventually_mem hy] with z hz
    exact representative_apply _ hz
  let r : sections E V := ⟨fun z ↦ α z.val, fun y hy ↦
    (hW hy).1.1.congr (he y hy).symm⟩
  refine ⟨V,i,hxW,r,Subtype.ext ?_⟩
  funext y
  exact (differential_congr e (he y.val y.property)).trans
    ((hW y.property).1.2.trans (representative_apply s.val (i y.property)))

variable (X)

theorem epi_d₁ : Epi (d₁ X e) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U s x hx
  obtain ⟨V,i,hv,r,hr⟩ := exists_exteriorSection e (U := U) s hx
  exact ⟨V,i,⟨r,hr⟩,hv⟩

end ComplexGeometry.HolomorphicDeRham
