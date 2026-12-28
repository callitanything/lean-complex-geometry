module

public import ComplexGeometry.Sheaf.Stalk.StalkScalarAction
public import Oka.LocalGeneration

/-!
# Finite generation of stalks over the holomorphic local ring
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer Oka.Stein.Thickening holomorphicGerms
open scoped moduleStalk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {U : Opens X} {x : X} {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem exists_sum_moduleGerm {I : Type} [Fintype I] {s : I → Sec A U}
    (hs : Generates A s) (hx : x ∈ U) (v : moduleStalk A x) :
    ∃ a : I → holomorphicGerms E x, ∑ j, a j • moduleGerm A hx (s j) = v := by
  obtain ⟨V,i,hv,t,rfl⟩ := exists_moduleGerm v hx
  obtain ⟨W,k,hw,a,ha⟩ := hs.expand i t x hv
  change I → HolomorphicFunction E W at a
  refine ⟨fun j ↦ ofOpen E hw (a j),?_⟩
  rw [← moduleGerm_res k hw t, ← ha, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← moduleGerm_res (k.trans i) hw (s j), ofOpen_smul_moduleGerm]
  rfl

theorem finite_moduleStalk (h : A.IsFiniteType) (x : X) :
    Module.Finite (holomorphicGerms E x) (moduleStalk A x) := by
  obtain ⟨U,hx,I,hI,s,hs⟩ := generating h x
  apply Module.Finite.of_fg_top
  let v := fun j ↦ moduleGerm A hx (s j)
  have he : Submodule.span (holomorphicGerms E x) (range v) = ⊤ := by
    apply top_unique
    intro t _
    exact (Submodule.mem_span_range_iff_exists_fun _).mpr (exists_sum_moduleGerm hs hx t)
  rw [← he]
  exact Submodule.fg_span (finite_range v)

end ComplexGeometry
