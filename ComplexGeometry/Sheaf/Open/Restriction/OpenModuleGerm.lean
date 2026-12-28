module

public import ComplexGeometry.Sheaf.Stalk.StalkScalarAction
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Taking germs of sections over the ring of functions on an open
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

/-- The germ map with the scalars on the open kept explicit. -/
def germMap (N : SheafOfModules.{0} (holomorphicStructureSheaf E X)) (hx : x ∈ U) :
    onOpen N U →ₛₗ[ofOpen E hx] moduleStalk N x where
  toFun := moduleGerm N hx
  map_add' a b := map_add (moduleGerm N hx) a b
  map_smul' a v := (ofOpen_smul_moduleGerm hx a v).symm

theorem germMap_restrict (e : V ≤ U) (hv : x ∈ V) (s : onOpen N U) :
    germMap N hv (restrict N e s) = germMap N (e hv) s :=
  moduleGerm_res e hv s

theorem germMap_eq_zero {hx : x ∈ U} {s : onOpen N U} (h : germMap N hx s = 0) :
    ∃ (W : Opens X) (_ : x ∈ W) (i : W ≤ U), restrict N i s = 0 :=
  moduleGerm_eq_zero h

variable {I : Type} [Fintype I]

theorem exists_common_ofOpen (hx : x ∈ U) (a : I → holomorphicGerms E x) :
    ∃ (V : Opens X) (_ : V ≤ U) (hv : x ∈ V) (f : I → HolomorphicFunction E V),
      ∀ i, ofOpen E hv (f i) = a i := by
  choose D e h t ht using fun i ↦ exists_ofOpen (a i) hx
  let V := U ⊓ ⨅ i, D i
  have hv : x ∈ V := by
    refine ⟨hx,?_⟩
    simp only [Opens.coe_iInf, Set.mem_iInter]
    exact h
  have k (i : I) : V ≤ D i := inf_le_right.trans (iInf_le D i)
  refine ⟨V,inf_le_left,hv,fun i ↦ holomorphicRestrict (k i) (t i),fun i ↦ ?_⟩
  exact (ofOpen_restrict (k i) hv (t i)).trans (ht i)

end HolomorphicModule

end ComplexGeometry
