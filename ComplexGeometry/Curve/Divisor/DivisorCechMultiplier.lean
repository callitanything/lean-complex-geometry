module

public import ComplexGeometry.Curve.Divisor.DivisorCech
public import ComplexGeometry.LineBundle.Cohomology.LineCechNaturality
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Map
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Maps of lines on cohomology in meromorphic coordinates

Equality on punctured neighbourhoods is sufficient. Normalization on
the support of a divisor need not preserve the preferred coordinates
at the centre.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open CategoryTheory Opposite
open TauCeti.Topology
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface

open LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] (D E : Function.locallyFinsupp B ℤ)
  (a : (line D).Hom (line E)) (f : MeromorphicFunction B)
  (hf : ∀ x, ((toWeil D x - toWeil E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x f)

theorem divisorSheafIso_naturality (ha : ∀ x, f.finitePart =ᶠ[𝓝[≠] x] a.val) :
    a.vectorSheafMap ≫ (divisorSheafIso E).hom =
      (divisorSheafIso D).hom ≫ divisorSheafMeromorphicMul f hf := by
  ext U s
  change (line D).sectionsOn U.unop at s
  apply (divisorSheafSectionsEquiv (toWeil E) U.unop).injective
  apply divisorSections_ext_nhdsNE
  intro x
  have hm := divisorSheafMeromorphicMul_hom_app_eventuallyEq f hf U.unop
    ((divisorSheafIso D).hom.hom.app U s) x
  have ht : Tendsto (Subtype.val : U.unop → B) (𝓝[≠] x) (𝓝[≠] x.val) :=
    ContinuousAt.tendsto_nhdsNE (x := x) continuous_subtypeVal.continuousAt Subtype.val_injective
  have hh := ht.eventually (ha x.val)
  have hD : ∀ᶠ y in 𝓝[≠] x, D y.val = 0 := by
    have h := (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp D.eq_zero_codiscreteWithin) x.val (mem_univ x.val)
    exact ht.eventually
      (h.mono fun y hy ↦ hy (mem_univ y))
  have hE : ∀ᶠ y in 𝓝[≠] x, E y.val = 0 := by
    have h := (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp E.eq_zero_codiscreteWithin) x.val (mem_univ x.val)
    exact ht.eventually
      (h.mono fun y hy ↦ hy (mem_univ y))
  filter_upwards [hm, hh, hD, hE] with y hy hya hyD hyE
  change (divisorSheafSectionsEquiv (toWeil E) U.unop
    ((divisorSheafIso E).hom.hom.app (op U.unop) (a.mapOn U.unop s))).val y =
    (divisorSheafSectionsEquiv (toWeil E) U.unop
      ((divisorSheafMeromorphicMul f hf).hom.app (op U.unop) ((divisorSheafIso D).hom.hom.app (op U.unop) s))).val y
  rw [divisorSheafIso_hom_app E, divisorSectionsEquiv_apply E _ _ _ hyE, Hom.mapOn_apply]
  rw [divisorSheafIso_hom_app D] at hy
  rw [divisorSectionsEquiv_apply D _ _ _ hyD, hya] at hy
  exact hy.symm

theorem divisorCechEquiv_naturality (ha : ∀ x, f.finitePart =ᶠ[𝓝[≠] x] a.val)
    (n : ℕ) (ξ : divisorCechCohomology (toWeil D) n) :
    divisorCechEquiv E n (divisorCechCohomologyMeromorphicMul f hf n ξ) =
      moduleCohomologyMap n a.moduleMap (divisorCechEquiv D n ξ) := by
  have hn := divisorSheafIso_naturality D E a f hf ha
  have hs : a.vectorSheafMap.hom ≫ (divisorSheafIso E).hom.hom =
      (divisorSheafIso D).hom.hom ≫ (divisorSheafMeromorphicMul f hf).hom := by
    exact congrArg (fun q ↦ q.hom) hn
  have hc : (divisorSheafIso D).inv.hom ≫ a.vectorSheafMap.hom =
      (divisorSheafMeromorphicMul f hf).hom ≫ (divisorSheafIso E).inv.hom := by
    apply (cancel_mono (divisorSheafIso E).hom.hom).mp
    rw [Category.assoc, hs, ← Category.assoc]
    simp
  have hmap := congrArg (fun q ↦ (cechCohomology (TopCat.of B) (ModuleCat.{0} ℂ) n).map q) hc
  simp only [Functor.map_comp] at hmap
  have he := ConcreteCategory.congr_hom hmap ξ
  simp only [ModuleCat.comp_apply] at he
  rw [divisorCechCohomologyMeromorphicMul_def]
  change (line E).cechCohomologyEquiv n
    ((cechCohomology (TopCat.of B) (ModuleCat.{0} ℂ) n).map (divisorSheafIso E).inv.hom
      ((cechCohomology (TopCat.of B) (ModuleCat.{0} ℂ) n).map
        (divisorSheafMeromorphicMul f hf).hom ξ)) =
    moduleCohomologyMap n a.moduleMap ((line D).cechCohomologyEquiv n
      ((cechCohomology (TopCat.of B) (ModuleCat.{0} ℂ) n).map (divisorSheafIso D).inv.hom ξ))
  rw [← he]
  exact cechCohomologyEquiv_naturality a n _

variable {ι κ : Type*} {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  (e : (line D).Iso L) (i : (line E).Iso K) (b : L.Hom K)

theorem divisorCechEquivOfIso_naturality
    (hb : ∀ x, f.finitePart =ᶠ[𝓝[≠] x] (i.symm.hom.comp (b.comp e.hom)).val)
    (n : ℕ) (ξ : divisorCechCohomology (toWeil D) n) :
    divisorCechEquivOfIso E i n (divisorCechCohomologyMeromorphicMul f hf n ξ) =
      moduleCohomologyMap n b.moduleMap (divisorCechEquivOfIso D e n ξ) := by
  let a₀ := i.symm.hom.comp (b.comp e.hom)
  have heq : i.hom.comp a₀ = b.comp e.hom := by
    apply Subtype.ext
    funext x
    change i.hom.val x * ((i.hom.val x)⁻¹ * (b.val x * e.hom.val x)) = _
    rw [← mul_assoc, mul_inv_cancel₀ (i.ne_zero x), one_mul]
    rfl
  change moduleCohomologyMap n i.hom.moduleMap
      (divisorCechEquiv E n (divisorCechCohomologyMeromorphicMul f hf n ξ)) =
    moduleCohomologyMap n b.moduleMap
      (moduleCohomologyMap n e.hom.moduleMap (divisorCechEquiv D n ξ))
  rw [divisorCechEquiv_naturality D E a₀ f hf hb n ξ,
    ← moduleCohomologyMap_comp, ← Hom.moduleMap_comp, heq,
    Hom.moduleMap_comp, moduleCohomologyMap_comp]

end ComplexGeometry.CurveDivisor
