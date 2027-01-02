module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalSheafComparison
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantAlong
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantOpenClass

/-!
# The class of a local cycle in rational singular cohomology
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

variable {X : Type} [TopologicalSpace X]
  (J : InjectiveResolution (GX (TopCat.of X) ℚ))
  {D V : Opens X}
  [T2Space ↥D] [ParacompactSpace ↥D] [T2Space ↥V] [ParacompactSpace ↥V]

def rationalOpenClass (hD : LocallyContractibleSpace ↥D) :
    S (firstCycles J).obj D →+ RationalCohomology ↥D 1 :=
  (RationalCohomology.sheafEquiv hD 1).toAddMonoidHom.comp (openClass J D)

theorem rationalOpenClass_eq_zero_iff (hD : LocallyContractibleSpace ↥D)
    (s : S (firstCycles J).obj D) :
    rationalOpenClass J hD s = 0 ↔
      ∃ t : S (J.cocomplex.X 0).obj D, (toFirstCycles J).hom.app (op D) t = s := by
  change RationalCohomology.sheafEquiv hD 1 (openClass J D s) = 0 ↔ _
  rw [← openClass_eq_zero_iff J D s]
  exact ⟨fun h ↦ (RationalCohomology.sheafEquiv hD 1).injective
    (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩

theorem surjective_rationalOpenClass (hD : LocallyContractibleSpace ↥D) :
    Function.Surjective (rationalOpenClass J hD) := by
  exact (RationalCohomology.sheafEquiv hD 1).surjective.comp
    (surjective_openClass J D)

theorem rationalOpenClass_res (hD : LocallyContractibleSpace ↥D)
    (hV : LocallyContractibleSpace ↥V) (e : V ≤ D)
    (s : S (firstCycles J).obj D) :
    rationalOpenClass J hV (res _ e s) =
      RationalCohomology.pullback (ContinuousMap.inclusion
        (show (V : Set X) ⊆ (D : Set X) from e)) 1 (rationalOpenClass J hD s) := by
  let f := ContinuousMap.inclusion (show (V : Set X) ⊆ (D : Set X) from e)
  change RationalCohomology.sheafEquiv hV 1 (openClass J V (res _ e s)) =
    RationalCohomology.pullback f 1 (RationalCohomology.sheafEquiv hD 1 (openClass J D s))
  rw [← RationalCohomology.sheafEquiv_pullConstant hD hV f]
  apply congrArg (RationalCohomology.sheafEquiv hV 1)
  have hp := pullConstant_openClass J (TopCat.ofHom f) s
  have hr := constantAlong_res J (Trace.incl (V : Set X))
    (Trace.top_le_tr (Set.Subset.refl (V : Set X))) e s
  change constantAlong J (Trace.incl (V : Set X)) _ (res _ e s) = _ at hr
  exact hr.trans hp.symm

end DirectImage

end ComplexGeometry
