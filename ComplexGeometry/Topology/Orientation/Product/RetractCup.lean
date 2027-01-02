module

public import ComplexGeometry.Topology.Cohomology.Linear.RetractClass
import ComplexGeometry.Topology.PointReplacement.PointCup
public import ComplexGeometry.Topology.Cohomology.Support.SupportedCup
public import ComplexGeometry.Topology.Cohomology.Support.SupportedPoint
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
import ComplexGeometry.Topology.Cohomology.Support.SupportedTop

/-!
# Evaluation of a cup product supported on an embedded manifold

The local condition concerns a single point of the source. It compares
the two local orientations by a relative cup product.
-/

public section

open CategoryTheory TauCeti Set Module
open scoped MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.Singular.Supported

variable {X Y E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace F Y] [ConnectedSpace Y]
  {M N : ModuleCat.{0} ℤ} {p q n : ℕ} {U : Set X}

theorem eval_cup_of_retraction
    (μ : M ⊗ N ⟶ M) (hpq : p + q = n)
    (o : HomologicalOrientation X E n) (hd : finrank ℝ E = n)
    (u : HomologicalOrientation Y F p) (hd' : finrank ℝ F = p)
    (f : C(Y, X)) (hU : IsOpen U) (hs : range f ⊆ U)
    (r : C(U, Y)) (hr : Function.LeftInverse r (intoSubset f hs))
    (hi : Function.Injective (TopCat.singularCohomologyMap (R := integerCoefficients.{0})
      (k := ℤ) (M := M) (TopCat.ofHom (intoSubset f hs)) p))
    (b : Supported (range f) N q) (y : Y)
    (hlocal : ∀ g : Supported {y} M p,
      localEval ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv
          (intoSubset f hs y) n).symm (o (f y)))
        (cup μ hpq (isClosed_singleton.preimage r.continuous)
          ((isCompact_range f.continuous).isClosed.preimage continuous_subtypeVal)
          (preimage_inter_range f hs r hr y) (fromPoint r g) (restrict U b)) =
        localEval (u y) g)
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ M p) :
    o.evalFundamentalClass hd M (ContinuousMap.id X)
      ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv μ p q n hpq a (forget b)) =
    u.evalFundamentalClass hd' M (ContinuousMap.id Y)
      (TopCat.singularCohomologyMap (TopCat.ofHom f) p a) := by
  obtain ⟨g,hg⟩ := bijective_forget_point (x := y) u hd' M |>.2
    (TopCat.singularCohomologyMap (TopCat.ofHom f) p a)
  exact (eval_cup_at_point μ hpq o hd hU (isCompact_range f.continuous).isClosed hs
    (mem_range_self y) (isClosed_singleton.preimage r.continuous)
    (preimage_inter_range f hs r hr y) a b (fromPoint r g)
    (forget_fromPoint f hs r hr hi a g hg)).trans ((hlocal g).trans
      ((eval_forget u hd' M g).symm.trans (congrArg _ hg)))

end ComplexGeometry.Singular.Supported
