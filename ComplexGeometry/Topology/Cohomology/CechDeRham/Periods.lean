module

public import ComplexGeometry.Topology.Cohomology.CechDeRham.SmoothCocycle
import ComplexGeometry.Topology.Cohomology.Evaluation.ChainEvaluation
public import ANNS.ChapterII.SingularEdgeCover
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods

/-!
# Periods and singular cocycles

If the periods of a closed form are the values of a singular cocycle, then integration of the form
and the cocycle agree on smooth simplices up to a coboundary.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory CategoryTheory.Limits Simplicial SSet TauCeti HomologicalComplex
open ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Manifold ContDiff

theorem differential_eq_faceSum {A : SSet.{0}} {k : ℕ} (v : A _⦋k⦌ → ℝ) :
    differential A ℝ k v = faceSum v := by
  funext x
  rw [differential_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zsmul_eq_mul]
  push_cast
  rfl

theorem faceSum_cocycle {A : SSet.{0}} {k : ℕ} (z : SC (G := ℝ) A k) : faceSum z.val = 0 :=
  (differential_eq_faceSum z.val).symm.trans z.property

variable {X : Type} [TopologicalSpace X] {k : ℕ}

theorem chainFunctional_realChain (v : (singularSet X) _⦋k⦌ → ℝ) (x : (chains X).X k) :
    (chainFunctional (A := singularSet X) (𝟙 (ModuleCat.of ℝ ℝ)) v).hom (realChain X k x) =
      (functionEquiv (singularSet X) ℝ k).symm v x := by
  let g := (chainFunctional (A := singularSet X) (𝟙 (ModuleCat.of ℝ ℝ)) v).hom
  have hadd (x y : (chains X).X k) : realChain X k (x + y) = realChain X k x + realChain X k y :=
    map_add (((TopCat.of X).restrictScalarsChainMap (Int.castRingHom ℝ) realUnit).f k).hom x y
  let f₀ : (chains X).X k →+ ℝ := AddMonoidHom.mk' (fun x ↦ g (realChain X k x)) fun x y ↦
    (congrArg g (hadd x y)).trans (map_add g _ _)
  let f : (chains X).X k →ₗ[ℤ] ℝ :=
    { f₀ with map_smul' := fun n x ↦ map_intCast_smul f₀ ℤ ℤ n x }
  refine LinearMap.congr_fun (functional_ext (f := f) (singularSet X) ℝ k fun s ↦ ?_) x
  rw [functionEquiv_symm_generator]
  have h := ConcreteCategory.congr_hom ((TopCat.of X).ιChainComplex_restrictScalarsChainMap_f
    (Int.castRingHom ℝ) realUnit s) (ULift.up 1)
  have h₁ : realChain X k (((singularSet X).ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) s).hom (ULift.up 1)) =
      ((singularSet X).ιChainComplex (R := ModuleCat.of ℝ ℝ) s).hom (1 : ℝ) := by
    refine h.trans ?_
    change ((singularSet X).ιChainComplex (R := ModuleCat.of ℝ ℝ) s).hom
      (realUnit.hom (ULift.up 1)) = _
    refine congrArg _ ?_
    exact realUnit_one
  change (chainFunctional (A := singularSet X) (𝟙 (ModuleCat.of ℝ ℝ)) v).hom (realChain X k _) = v s
  rw [h₁]
  have h₂ := congrArg (fun f ↦ f.hom (1 : ℝ))
    (ι_chainFunctional (A := singularSet X) (𝟙 (ModuleCat.of ℝ ℝ)) v s)
  exact h₂.trans (mul_one (v s))

/-- The values of the class of a cocycle on integral homology do not depend on whether chains have
integral or real coefficients. -/
theorem realValues_functionCocycle (z : SC (G := ℝ) (singularSet X) k) (c : IntegralHomology X k) :
    realValues X k ((realCochains X).homologyπ k (functionCocycle z.val (faceSum_cocycle z))) c =
      evalSingular X ℝ k (ordinaryClass (TopCat.of X) ℝ k z) c := by
  obtain ⟨c, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (chains X) k c
  refine (realValues_homologyπ _ c).trans (Eq.trans ?_ ((LinearMap.congr_fun
    (evalSingular_ordinaryClass z) _).trans (chainEval_homologyπ (functional z)
      (functional_closed z) c)).symm)
  refine Eq.trans ?_ (chainFunctional_realChain z.val _)
  exact congrArg (fun f ↦ f.hom (realChain X k ((chains X).iCycles k c)))
    (iCycles_functionCocycle z.val (faceSum_cocycle z))

section Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] {k : ℕ}

theorem faceSum_sub {A : SSet.{0}} {k : ℕ} (v v' : A _⦋k⦌ → ℝ) (x : A _⦋k + 1⦌) :
    faceSum (fun y ↦ v y - v' y) x = faceSum v x - faceSum v' x := by
  simp only [faceSum, mul_sub, Finset.sum_sub_distrib]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem integral_add_form (s : SmoothSimplex I M k) (α β : SmoothForm I M ℝ k) :
    s.integral (α + β).val = s.integral α.val + s.integral β.val := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  exact SmoothSimplex.integral_add s (α.isSmoothForm.of_le (by simp))
    (β.isSmoothForm.of_le (by simp))

/-- If the integrals of a closed form are the coboundary of `u`, then the form has a primitive whose
integrals differ from `u` by a coboundary. -/
theorem exists_primitive_and_function (τ : closedForms I M (k + 2))
    {u : SmoothSimplex I M (k + 1) → ℝ} (h : ∀ s : SmoothSimplex I M (k + 2),
      s.integral τ.val.val = faceSum (A := (smoothSingularSubcomplex I M : SSet)) u s) :
    ∃ (α : SmoothForm I M ℝ (k + 1)) (g : SmoothSimplex I M k → ℝ),
      τ.val = mextDerivₗ I (k + 1) α ∧ ∀ s : SmoothSimplex I M (k + 1),
        u s = s.integral α.val + faceSum (A := (smoothSingularSubcomplex I M : SSet)) g s := by
  obtain ⟨α, hα⟩ := exists_primitive_of_integral_eq_faceSum τ h
  let F (s : SmoothSimplex I M (k + 1)) : ℝ := u s - s.integral α.val
  have hF : faceSum (A := (smoothSingularSubcomplex I M : SSet)) F = 0 := by
    funext s
    refine (faceSum_sub _ _ s).trans ?_
    rw [faceSum_integral_eq, ← hα, h s, sub_self]
    rfl
  obtain ⟨θ, g, hg⟩ := exists_closedForm_of_faceSum_eq_zero hF
  refine ⟨α + θ.val, g, ?_, fun s ↦ ?_⟩
  · rw [map_add, ← hα, (mem_closedForms_iff_mextDerivₗ_eq_zero I θ.val).mp θ.property, add_zero]
  · rw [integral_add_form]
    linarith [hg s]

end Manifold

section Periods

local notation "P" => ModuleCat.of ℝ ℝ

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}

/-- **The comparison with singular cocycles.** If the periods of a closed form are the values of a
singular cocycle, then the two agree on smooth simplices up to a coboundary. -/
theorem exists_faceSum_of_periods_eq (σ : closedForms 𝓘(ℝ, E) M (k + 1))
    (z : SC (G := ℝ) (singularSet M) (k + 1))
    (h : ∀ c, deRhamPeriodEquiv E M (k + 1) (deRhamCohomology.mk 𝓘(ℝ, E) (k + 1) σ) c =
      evalSingular M ℝ (k + 1) (ordinaryClass (TopCat.of M) ℝ (k + 1) z) c) :
    ∃ w : SmoothSimplex 𝓘(ℝ, E) M k → ℝ, ∀ s : SmoothSimplex 𝓘(ℝ, E) M (k + 1),
      z.val s.val = s.integral σ.val.val +
        faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) M : SSet)) w s := by
  let K : SSet.{0} := smoothSingularSubcomplex 𝓘(ℝ, E) M
  let ι := (smoothSingularSubcomplex 𝓘(ℝ, E) M).ι
  let F (s : SmoothSimplex 𝓘(ℝ, E) M (k + 1)) : ℝ := z.val s.val
  have hF : faceSum (A := K) F = 0 := by
    funext s
    exact congrFun (faceSum_cocycle z) s.val
  have hr : realValues M (k + 1) (deRhamHom 𝓘(ℝ, E) M (k + 1)
      (deRhamCohomology.mk 𝓘(ℝ, E) (k + 1) σ)) = realValues M (k + 1)
        ((realCochains M).homologyπ (k + 1) (functionCocycle z.val (faceSum_cocycle z))) :=
    AddMonoidHom.ext fun c ↦ (h c).trans (realValues_functionCocycle z c).symm
  have hc := (bijective_realValues M (k + 1)).injective hr
  have hi := (homologyMap_cochainComplexMap_deRhamHom 𝓘(ℝ, E) M (k + 1)
    (deRhamCohomology.mk 𝓘(ℝ, E) (k + 1) σ)).symm
  rw [hc, integration_mk_eq] at hi
  have hm : homologyMap (cochainComplexMap (R := P) (k := ℝ) (M := P) ι) (k + 1)
      ((realCochains M).homologyπ (k + 1) (functionCocycle z.val (faceSum_cocycle z))) =
        ((K.chainComplex P).linearYonedaObj ℝ P).homologyπ (k + 1) (functionCocycle F hF) := by
    refine (moduleCat_homologyMap_homologyπ _ _ _).trans (congrArg _ ?_)
    apply moduleCat_iCycles_injective
    rw [iCycles_functionCocycle]
    refine (moduleCat_iCycles_cyclesMap_apply _ _ _ _).trans ?_
    refine (congrArg (fun u : ((singularSet M).chainComplex P).X (k + 1) ⟶ P ↦
      (chainComplexMap ι P).f (k + 1) ≫ u) (iCycles_functionCocycle z.val _)).trans ?_
    exact map_chainFunctional (𝟙 P) ι z.val
  obtain ⟨w, hw⟩ := exists_faceSum_of_homologyπ_eq hF (faceSum_integral σ) (hm.symm.trans hi.symm)
  exact ⟨w, fun s ↦ eq_add_of_sub_eq' (hw s)⟩

end Periods

end ComplexGeometry.Singular
