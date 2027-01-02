module

public import ComplexGeometry.Divisor.Multiplicity.MaximalVanishing
import ComplexGeometry.Divisor.Arc.ArcOrderMap
import ComplexGeometry.AnalyticSet.Arc.ComponentArc
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.AnalyticSet.Hypersurface.ContainedHypersurface
import ComplexGeometry.Divisor.Arc.ArcOrderSum
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.Divisor.Residual.ResidualTensor
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.Surface.Normalization.Intersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Existence of a maximal subdivisor on which a given section vanishes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}
variable {a : K.sections} {b : K.Hom L}
variable {u : moduleCohomology A 0}
  {ν : Type*} {N : LineCocycle E M ν} {r : N.sections}

/-- Only the zero set of the original equation is required to be compact.
The line module can be arbitrary in this existence statement. -/
theorem exists_isMaximalVanishing (hd : Dense {x | s.val x ≠ 0})
    (hc : IsCompact {x | s.val x = 0}) (u : moduleCohomology A 0) :
    ∃ (κ : Type) (K : LineCocycle E M κ) (a : K.sections) (b : K.Hom L),
      IsMaximalVanishing s u a b := by
  classical
  let Z := {x | s.val x = 0}
  have hZ := isAnalyticHypersurface_of_dense_nonzero hd
  let I := ↥(analyticComponents E Z)
  let : Fintype I := (hZ.finite_analyticComponents hc).fintype
  choose c hmem htrans using fun i : I ↦ hZ.exists_transverseArc_component i.property
  have hat (i : I) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (c i) 0 := (htrans i).1
  let P : ℕ → Prop := fun n ↦
    ∃ (κ : Type) (K : LineCocycle E M κ) (a : K.sections) (b : K.Hom L),
      b.mapSections a = s ∧ VanishesOn u a ∧
      ∑ i, ((K.homLine L).orderAlong b (c i)).toNat = n
  have hex : ∃ n, P n := by
    obtain ⟨e,v,he,hn⟩ := exists_unit_factor s
    exact ⟨_,Unit,trivial E M,e,v,he,vanishesOn_of_nowhere_zero u hn,rfl⟩
  obtain ⟨κ,J,t,f,he,hv,hm⟩ := Nat.find_spec hex
  refine ⟨κ,J,t,f,he,hv,?_⟩
  intro N r hr huv y hy
  have hrZ : {x | r.val x = 0} ⊆ Z := fun _ hx ↦
    zero_of_residual he (zero_of_dividesSection hr hx)
  have hdr := dense_of_dividesSection hr (dense_nonzero_factors he hd).2
  obtain ⟨T,hT,hs⟩ := hZ.exists_component_subset
    (isAnalyticHypersurface_of_dense_nonzero hdr) hrZ ⟨y,hy⟩
  let i : I := ⟨T,hT⟩
  obtain ⟨g,hg⟩ := hr
  have ht (j : I) : (J.homLine L).orderAlong (g.mapSections r) (c j) ≠ ⊤ := by
    rw [hg]
    apply orderAlong_ne_top_of_eventually_ne_zero (hat j)
    exact (htrans j).eventually_notMem.mono fun _ h h0 ↦ h (zero_of_residual he h0)
  have hlt := sum_orderAlong_quotient_lt g r hat ht (b := i) (hs (hmem i))
  rw [hg,hm] at hlt
  apply Nat.find_min hex hlt
  refine ⟨κ × M,J.tensor N,J.tensorSections N t r,(residualIso J N L).sectionsEquiv g,
    ?_,huv,?_⟩
  · rw [residualIso_mapSections,hg,he]
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg ENat.toNat
      ((residualIso J N L).orderAlong_eq g (hat j))

end LineCocycle

end ComplexGeometry
