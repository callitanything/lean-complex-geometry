module

public import ComplexGeometry.Topology.Covering.Components.FundamentalEquiv
public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz

/-!
# First homology under equivalences of fundamental groups and of spaces
-/

@[expose] public noncomputable section

namespace ComplexGeometry.FirstHomology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [PathConnectedSpace X] [PathConnectedSpace Y] {x : X} {y : Y}

def equivOfFundamentalGroup (e : FundamentalGroup X x ≃* FundamentalGroup Y y) :
    FirstHomology X ≃+ FirstHomology Y :=
  ((firstHomologyEquivAbelianization x).trans e.abelianizationCongr.toAdditive).trans
    (firstHomologyEquivAbelianization y).symm

theorem equivOfFundamentalGroup_hurewicz (e : FundamentalGroup X x ≃* FundamentalGroup Y y)
    (g : FundamentalGroup X x) :
    equivOfFundamentalGroup e (hurewicz x g).toAdd = (hurewicz y (e g)).toAdd := by
  apply (firstHomologyEquivAbelianization y).injective
  rw [equivOfFundamentalGroup, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    AddEquiv.trans_apply, firstHomologyEquivAbelianization_hurewicz,
    firstHomologyEquivAbelianization_hurewicz]
  rfl

def homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    FirstHomology X ≃+ FirstHomology Y :=
  equivOfFundamentalGroup (fundamentalGroupEquivOfHomotopy e x)

universe u

theorem homotopyEquiv_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (a : FirstHomology X) :
    homotopyEquiv e x a = map e.toFun a := by
  obtain ⟨g, hg⟩ := (isAbelianization_hurewicz x).surjective (.ofAdd a)
  have h : (hurewicz x g).toAdd = a := congrArg Multiplicative.toAdd hg
  rw [← h, homotopyEquiv, equivOfFundamentalGroup_hurewicz, hurewicz_map]
  rfl

end ComplexGeometry.FirstHomology
