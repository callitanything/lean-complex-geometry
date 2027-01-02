module

import ComplexGeometry.Sheaf.Period.Variation.EquationMatrix
public import ComplexGeometry.Sheaf.Period.Variation.FiberRelations
import ComplexGeometry.Sheaf.Period.Variation.MarkedSection
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLocallyFree
import ComplexGeometry.Fibration.Parallel.RegularRationalSections
public import ComplexGeometry.Algebra.Period.LocalEquations
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Sheaf.Module.Tuple.TupleExpansion
import ComplexGeometry.Sheaf.Period.Variation.FrameBound
import Mathlib.RingTheory.PicardGroup

/-!
# Local equations for the period relations of a smooth family of curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module HolomorphicModule

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (a : E ≃ₗ[ℂ] ℂ × ℂ)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  [SecondCountableTopology X] [SecondCountableTopology B] [Nontrivial B]
  {F I : Type} [TopologicalSpace F] [Fintype I]
  {u : ℂ → B} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  (he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val)
  (x : Basis I ℚ (RationalCohomology F 1))

include hu he hc in
set_option backward.isDefEq.respectTransparency false in
theorem hasEquations_fiberPeriodRelations :
    PeriodKernel.HasEquations (fun t ↦ fiberPeriodRelations hp hpr a (u t) (fun y _ ↦ hd y) (e t) x) := by
  classical
  intro t
  have d : finrank ℂ E = 2 := by rw [a.finrank_eq, finrank_prod]; simp
  have hsurj : Surjective p := fun b ↦ (hc b).nonempty
  have hn (b : B) : ∃ y, p y ≠ b := by
    obtain ⟨c,hc'⟩ := exists_ne b
    obtain ⟨y,hy⟩ := hsurj c
    exact ⟨y,hy ▸ hc'⟩
  obtain ⟨D,ht,J,hJ,r,hr⟩ := exists_freeTuple_holomorphicFirstDirectImage hp hpr hc d (u t)
  have prod := hasProductBasis_regularValues (U := D) hp hpr hsurj (fun y _ ↦ hd y)
  obtain ⟨U,i,ht',hU,⟨w⟩⟩ := prod (le_refl D) ⟨u t,ht⟩
  have htU : u t ∈ U := ht'
  have hs := hr.restrict i
  choose v hv using fun k ↦ exists_section_of_marked_class hp hpr hu.continuous e he htU w (x k)
  choose f hf using fun k ↦ hs.exists_coeff (v k)
  obtain ⟨A,hA,hAf⟩ := exists_period_equation_matrix hu htU f
  refine ⟨J,hJ,A,twice_card_frame_le_marking hp hpr a (u t) (fun y _ ↦ hd y)
    (hn _) htU hs (hc _) (e t) x,hA,?_⟩
  filter_upwards [hu.continuous.continuousAt (U.isOpen.mem_nhds htU),
    eventually_all.mpr hv] with z hz hvz
  intro l
  rw [hAf z hz]
  refine mem_fiberPeriodRelations_iff hp hpr a (u z) (fun y _ ↦ hd y)
    (e z) x hz (hn _) hs v f hf ?_ l
  intro A k
  let := A.chartedSpace
  let : CompactSpace ↥(p ⁻¹' {u z}) := isCompact_iff_compactSpace.mp
    (hpr.isCompact_preimage isCompact_singleton)
  exact hvz k hz A.contMDiff_val

end ComplexGeometry
