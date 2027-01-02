module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.UpperAffine
import ComplexGeometry.Topology.Covering.Deck.CoverTower
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Covering.Quotient

/-!
# The upper half-plane times the complex line
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

def inoueDomain : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{x | 0 < x.1.im}, isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)⟩

abbrev InouePlane := ↥inoueDomain

namespace InouePlane

def base : InouePlane := ⟨(Complex.I, 0), show 0 < Complex.I.im by simp⟩

theorem convex : Convex ℝ (inoueDomain : Set (ℂ × ℂ)) :=
  (convex_Ioi (0 : ℝ)).linear_preimage (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℂ))

instance : ContractibleSpace InouePlane := convex.contractibleSpace ⟨_, base.property⟩

instance : LocallyCompactSpace InouePlane := inoueDomain.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
instance : LocallyPathConnectedSpace InouePlane := inoueDomain.isOpen.locallyPathConnectedSpace

def height (x : InouePlane) := x.val.1.im

theorem height_pos (x : InouePlane) : 0 < height x := x.property

@[fun_prop] theorem continuous_height : Continuous height := by unfold height; fun_prop

instance : MulAction UpperAffine InouePlane where
  smul g x := ⟨g.affine.apply x.val, show 0 < (g.affine.apply x.val).1.im by
    rw [g.affine_im]
    exact mul_pos g.pos x.property⟩
  one_smul x := Subtype.ext (show (1 : UpperAffine).affine.apply x.val = _ by
    simp [UpperAffine.affine, AffineFiberMap.apply])
  mul_smul g h x := Subtype.ext (g.affine_mul h x.val)

theorem val_smul (g : UpperAffine) (x : InouePlane) :
    (g • x).val = g.affine.apply x.val := rfl

theorem height_smul (g : UpperAffine) (x : InouePlane) :
    height (g • x) = g.a * height x := g.affine_im x.val

theorem holomorphic_smul (g : UpperAffine) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun x : InouePlane ↦ g • x) := by
  apply (ContMDiff.subtypeVal_comp_iff inoueDomain _).mp
  exact g.affine.contDiff.contMDiff.comp contMDiff_subtypeVal

instance : ContinuousConstSMul UpperAffine InouePlane := ⟨fun g ↦ (holomorphic_smul g).continuous⟩

instance (H : Subgroup UpperAffine) : ContMDiffConstSMul 𝓘(ℂ, ℂ × ℂ) ∞ H InouePlane :=
  ⟨fun g ↦ holomorphic_smul g.val⟩

theorem fundamentalGroup {Y : Type*} [TopologicalSpace Y] {p : InouePlane → Y}
    {H : Subgroup UpperAffine} (hp : IsQuotientCoveringMap p H) (y : Y) :
    Nonempty (FundamentalGroup Y y ≃* H) :=
  nonempty_fundamentalGroup_equiv_of_quotient hp y

end InouePlane

end ComplexGeometry
