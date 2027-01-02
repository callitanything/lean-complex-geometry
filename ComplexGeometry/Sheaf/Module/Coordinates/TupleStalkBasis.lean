module

public import ComplexGeometry.Sheaf.Open.Restriction.OpenModuleGerm
import ComplexGeometry.Sheaf.Module.Local.FiniteModuleStalk
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
import ComplexGeometry.Sheaf.Module.Tuple.TupleExpansion

/-!
# A local frame gives a basis of the stalk
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite holomorphicGerms Oka.Transfer
open scoped moduleStalk

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

theorem Independent.linearIndependent_germs (h : Independent s) (hx : x ∈ U) :
    LinearIndependent (holomorphicGerms E x) (fun i ↦ germMap N hx (s i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  obtain ⟨V,j,hv,f,hf⟩ := exists_common_ofOpen hx a
  have he : germMap N hv (∑ i, f i • restrict N j (s i)) = 0 := by
    rw [map_sum]
    simpa only [map_smulₛₗ,germMap_restrict,hf] using ha
  obtain ⟨W,hw,k,hk⟩ := germMap_eq_zero he
  have hr : IsRelation s (k.trans j) (fun i ↦ holomorphicRestrict k (f i)) := by
    change ∑ i, holomorphicRestrict k (f i) • restrict N (k.trans j) (s i) = 0
    simpa only [map_sum,map_smulₛₗ,restrict_restrict] using hk
  rw [← hf i, ← ofOpen_restrict k hw, h _ hr i, map_zero]

theorem span_germs_eq_top (h : Oka.Stein.Thickening.Generates N s) (hx : x ∈ U) :
    Submodule.span (holomorphicGerms E x) (range fun i ↦ germMap N hx (s i)) = ⊤ := by
  apply top_unique
  intro t _
  exact (Submodule.mem_span_range_iff_exists_fun _).mpr (exists_sum_moduleGerm h hx t)

/-- Germs of a frame form a basis of the stalk over the local ring. -/
def IsFreeTuple.stalkBasis (h : IsFreeTuple s) (hx : x ∈ U) :
    Module.Basis I (holomorphicGerms E x) (moduleStalk N x) :=
  Module.Basis.mk (h.2.linearIndependent_germs hx) (span_germs_eq_top h.1 hx).ge

theorem IsFreeTuple.stalkBasis_apply (h : IsFreeTuple s) (hx : x ∈ U) (i : I) :
    h.stalkBasis hx i = germMap N hx (s i) := by
  simp [IsFreeTuple.stalkBasis]

end HolomorphicModule

end ComplexGeometry
