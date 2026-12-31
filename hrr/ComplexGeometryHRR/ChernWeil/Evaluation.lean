module

public import ComplexGeometryHRR.ChernWeil.ComplexCohomology
public import ComplexGeometryHRR.ChernWeil.ProjectiveDegreeTwo
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPullback

/-!
# Values of complex classes on integral homology

A class with complex coefficients has a value on every integral cycle. On the image of an integral
class it is the value of that class, and on a de Rham class it is the period. In both cases it
depends only on the homology class of the cycle.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite
open ComplexGeometry ComplexGeometry.Singular AtiyahSinger TauCeti TauCeti.ChainComplex
open scoped Simplicial Manifold ContDiff

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The pairing of a complex function on singular simplices with integral chains. -/
def chainPairing (v : (singularSet X) _⦋n⦌ → ℂ) : (chains X).X n ⟶ ModuleCat.of ℤ ℂ :=
  Limits.Cofan.IsColimit.desc
    ((singularSet X).isColimitChainComplexXCofan integerCoefficients.{0} n) fun σ ↦
      ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ ℂ (v σ)).comp
      (ULift.moduleEquiv (M := ℤ) (R := ℤ)).toLinearMap)

theorem chainPairing_simplex (v : (singularSet X) _⦋n⦌ → ℂ) (σ : (singularSet X) _⦋n⦌) :
    chainPairing v (simplexGenerator (singularSet X) σ) = v σ := by
  have h := ConcreteCategory.congr_hom (Limits.Cofan.IsColimit.fac
    ((singularSet X).isColimitChainComplexXCofan integerCoefficients.{0} n)
      (fun σ ↦ ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ ℂ (v σ)).comp
        (ULift.moduleEquiv (M := ℤ) (R := ℤ)).toLinearMap)) σ) (ULift.up 1)
  refine h.trans ?_
  change (1 : ℤ) • v σ = _
  exact one_smul ℤ _

/-- Homomorphisms on integral chains are determined on simplices. -/
theorem chain_moduleHom_ext {A : ModuleCat.{0} ℤ} {f g : (chains X).X n ⟶ A}
    (h : ∀ σ, f (simplexGenerator (singularSet X) σ) = g (simplexGenerator (singularSet X) σ)) :
    f = g :=
  ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (chain_hom_ext h))

theorem chainPairing_add (v w : (singularSet X) _⦋n⦌ → ℂ) (x : (chains X).X n) :
    chainPairing (v + w) x = chainPairing v x + chainPairing w x := by
  have h : chainPairing (v + w) = chainPairing v + chainPairing w := by
    refine chain_moduleHom_ext fun σ ↦ ?_
    refine (chainPairing_simplex _ σ).trans ?_
    exact (congrArg₂ (· + ·) (chainPairing_simplex v σ) (chainPairing_simplex w σ)).symm
  exact ConcreteCategory.congr_hom h x

theorem chainPairing_smul (z : ℂ) (v : (singularSet X) _⦋n⦌ → ℂ) (x : (chains X).X n) :
    chainPairing (z • v) x = z * chainPairing v x := by
  have h : chainPairing (z • v) = chainPairing v ≫
      ModuleCat.ofHom (LinearMap.mulLeft ℤ z) := by
    refine chain_moduleHom_ext fun σ ↦ ?_
    refine (chainPairing_simplex _ σ).trans ?_
    exact (congrArg (z * ·) (chainPairing_simplex v σ)).symm
  exact ConcreteCategory.congr_hom h x

/-- The pairing with a coboundary is the pairing with the boundary. -/
theorem chainPairing_d (v : (singularSet X) _⦋n⦌ → ℂ) (x : (chains X).X (n + 1)) :
    chainPairing (fun σ ↦ ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) * v ((singularSet X).δ i σ)) x =
      chainPairing v ((chains X).d (n + 1) n x) := by
  have h : chainPairing (fun σ ↦ ∑ i : Fin (n + 2),
      (-1 : ℂ) ^ (i : ℕ) * v ((singularSet X).δ i σ)) =
      (chains X).d (n + 1) n ≫ chainPairing v := by
    refine chain_moduleHom_ext fun σ ↦ ?_
    refine (chainPairing_simplex _ σ).trans ?_
    have hd := ConcreteCategory.congr_hom
      ((singularSet X).ιChainComplex_d (R := integerCoefficients.{0}) σ) (ULift.up 1)
    refine Eq.trans ?_ (congrArg (chainPairing v) hd).symm
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Eq.trans ?_ ((map_zsmul (chainPairing v).hom.toAddMonoidHom ((-1 : ℤ) ^ (i : ℕ))
      (simplexGenerator (singularSet X) ((singularSet X).δ i σ))).trans
        (congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·)
        (chainPairing_simplex v ((singularSet X).δ i σ)))).symm
    rw [zsmul_eq_mul]
    norm_num
  exact ConcreteCategory.congr_hom h x

/-- The values of a complex cochain on simplices. -/
def cochainValue (φ : (singularCochains ℂ X).X n) (σ : (singularSet X) _⦋n⦌) : ℂ :=
  (singularCochainEquiv ℂ X n φ σ).down

/-- The value of a cocycle on an integral cycle, as a function of the cocycle. -/
def cocyclePairing (z : (chains X).cycles n) : singularCocycles ℂ X n →ₗ[ℂ] ℂ where
  toFun b := chainPairing (cochainValue b.val) ((chains X).iCycles n z)
  map_add' a b := by
    rw [← chainPairing_add]
    refine congrArg (fun v ↦ chainPairing v _) (funext fun σ ↦ ?_)
    change (singularCochainEquiv ℂ X n (a.val + b.val) σ).down = _
    rw [map_add]
    rfl
  map_smul' r a := by
    refine Eq.trans ?_ (chainPairing_smul r _ _)
    refine congrArg (fun v ↦ chainPairing v _) (funext fun σ ↦ ?_)
    change (singularCochainEquiv ℂ X n (r • a.val) σ).down = _
    rw [map_smul]
    rfl

theorem cocyclePairing_eq_zero (z : (chains X).cycles n) (b : singularCocycles ℂ X n)
    (h : b ∈ singularCoboundaries ℂ X n) : cocyclePairing z b = 0 := by
  let C := singularCochains ℂ X
  obtain ⟨β, hβ⟩ := h
  have hval : C.dTo n β = b.val := congrArg Subtype.val hβ
  cases n with
  | zero =>
    have hd : C.dTo 0 = 0 := C.shape _ _ (by simp)
    have hb : b = 0 := Subtype.ext (hval.symm.trans (by rw [hd]; rfl))
    rw [hb, map_zero]
  | succ k =>
    have hrel : (ComplexShape.up ℕ).Rel k (k + 1) := rfl
    obtain ⟨γ, hγ⟩ : ∃ γ : C.X k, C.d k (k + 1) γ = b.val := by
      refine ⟨(C.xPrevIso hrel).hom β, ?_⟩
      rw [← hval, C.dTo_eq hrel]
      rfl
    have hv : cochainValue b.val = fun σ ↦ ∑ i : Fin (k + 2),
        (-1 : ℂ) ^ (i : ℕ) * cochainValue γ ((singularSet X).δ i σ) := by
      funext σ
      rw [← hγ]
      exact cochainEquiv_d γ σ
    change chainPairing (cochainValue b.val) _ = 0
    rw [hv, chainPairing_d]
    exact (congrArg (chainPairing (cochainValue γ))
      (moduleCat_d_iCycles_apply (chains X) (k + 1) k z)).trans (map_zero _)

/-- The value of a complex class on an integral cycle. -/
def cycleValue (z : (chains X).cycles n) : singularCohomology ℂ X n →ₗ[ℂ] ℂ :=
  ((singularCoboundaries ℂ X n).liftQ (cocyclePairing z) (cocyclePairing_eq_zero z)).comp
    ((singularCochains ℂ X).sc n).moduleCatHomologyIso.hom.hom

theorem cycleValue_cocycleClass (z : (chains X).cycles n) (b : singularCocycles ℂ X n) :
    cycleValue z (singularCocycleClass ℂ X n b) =
      chainPairing (cochainValue b.val) ((chains X).iCycles n z) := by
  have h : ((singularCochains ℂ X).sc n).moduleCatHomologyIso.hom
      (singularCocycleClass ℂ X n b) = (singularCoboundaries ℂ X n).mkQ b :=
    Iso.inv_hom_id_apply _ _
  exact congrArg _ h

/-- The class of an integral cycle. -/
def cycleClass (z : (chains X).cycles n) : IntegralHomology X n := (chains X).homologyπ n z

section Integral

-- The borrowed cohomology uses this integral scalar action.
attribute [local instance 2000] ModuleCat.instLinear

/-- The integral value of an integral class on an integral homology class. -/
def integralValue (c : singularCohomology ℤ X n) (u : IntegralHomology X n) : ℤ :=
  (((TopCat.of X).singularKronecker ℤ n c).hom u : integerCoefficients.{0}).down

/-- The value of an integral class. -/
theorem cycleValue_complexClass (z : (chains X).cycles n) (c : singularCohomology ℤ X n) :
    cycleValue z (complexClass c) = (integralValue c (cycleClass z) : ℂ) := by
  obtain ⟨a, rfl⟩ := moduleCat_homologyπ_surjective (singularCochains ℤ X) n c
  have hc := IndexInterop.CupComparison.cocycle_class_eq ℤ X n a
  have hv := IndexInterop.CupComparison.cocycle_value_eq ℤ X n a
  let b := ((singularCochains ℤ X).sc n).moduleCatCyclesIso.hom a
  have h₁ : complexClass ((singularCochains ℤ X).homologyπ n a) =
      singularCocycleClass ℂ X n (singularCocycleChangeCoefficients ℂ X n b) :=
    (congrArg complexClass hc.symm).trans
      (singularCohomologyChangeCoefficients_cocycleClass ℂ X n b)
  rw [h₁, cycleValue_cocycleClass]
  let u : (chains X).X n ⟶ integerCoefficients.{0} := (singularCochains ℤ X).iCycles n a
  have hk : integralValue ((singularCochains ℤ X).homologyπ n a) (cycleClass z) =
      (u ((chains X).iCycles n z)).down := by
    rw [integralValue, TopCat.singularKronecker_def]
    exact congrArg ULift.down (TauCeti.ChainComplex.kronecker_homologyπ_homologyπ (k := ℤ)
      (X := (TopCat.toSSet.obj (TopCat.of X)).chainComplex (singularCoefficient ℤ))
      (Y := singularCoefficient ℤ) n a z)
  rw [hk]
  refine DFunLike.congr_fun (chain_hom_ext (f := (chainPairing _).hom.toAddMonoidHom)
    (g := (Int.castAddHom ℂ).comp ((AddEquiv.ulift (α := ℤ)).toAddMonoidHom.comp
      u.hom.toAddMonoidHom)) (fun σ ↦ ?_)) _
  refine (chainPairing_simplex _ σ).trans ?_
  refine (congrArg ULift.down (singularCochainsChangeCoefficients_apply ℂ X n b.val σ)).trans ?_
  rw [hv]
  rfl

end Integral

/-- The value of a class of a real form with a complex factor. -/
theorem cycleValue_toSingular (z : (chains X).cycles n) (w : ℂ) (a : RealCohomology X n) :
    cycleValue z (toSingular X n (toComplexValues X n w a)) =
      (realValues X n a (cycleClass z) : ℂ) * w := by
  obtain ⟨φ, rfl⟩ := moduleCat_homologyπ_surjective (realCochains X) n a
  let L := (singularSet X).chainComplex (ModuleCat.of ℝ ℝ) |>.linearYonedaObjMap ℝ
    (complexCoefficient w)
  have h₁ : toComplexValues X n w ((realCochains X).homologyπ n φ) =
      (valuedCochains X).homologyπ n (cyclesMap L n φ) :=
    ConcreteCategory.congr_hom (homologyπ_naturality L n) φ
  obtain ⟨b, hb⟩ := exists_complexCocycle (cyclesMap L n φ)
  rw [h₁, toSingular_homologyπ _ b hb, cycleValue_cocycleClass, cycleClass,
    realValues_homologyπ]
  let u : (realChains X).X n ⟶ ModuleCat.of ℝ ℝ := (realCochains X).iCycles n φ
  have hi := moduleCat_iCycles_cyclesMap_apply (realCochains X) n L φ
  refine DFunLike.congr_fun (chain_hom_ext (f := (chainPairing _).hom.toAddMonoidHom)
    (g := (AddMonoidHom.mulRight w).comp (Complex.ofRealHom.toAddMonoidHom.comp
      (u.hom.toAddMonoidHom.comp ((TopCat.of X).restrictScalarsChainMap (Int.castRingHom ℝ)
        realUnit |>.f n).hom.toAddMonoidHom))) (fun σ ↦ ?_)) _
  refine (chainPairing_simplex _ σ).trans ((hb σ).trans ?_)
  refine (congrArg (fun q ↦ simplexValue q σ) hi).trans ?_
  have hs := ConcreteCategory.congr_hom ((TopCat.of X).ιChainComplex_restrictScalarsChainMap_f
    (Int.castRingHom ℝ) realUnit σ) (ULift.up 1)
  refine Eq.trans ?_ (congrArg (fun y ↦ ((u y : ℝ) : ℂ) * w) hs).symm
  have h1 : (realUnit ≫ (ModuleCat.restrictScalars (Int.castRingHom ℝ)).map
      ((singularSet X).ιChainComplex σ)) (ULift.up 1) =
      (singularSet X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ (1 : ℝ) :=
    congrArg ((singularSet X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ) realUnit_one
  refine Eq.trans ?_ (congrArg (fun y ↦ ((u y : ℝ) : ℂ) * w) h1).symm
  refine (congrArg (fun q ↦ simplexValue q σ) (ChainComplex.linearYonedaObjMap_f_hom_apply ℝ
    ((singularSet X).chainComplex (ModuleCat.of ℝ ℝ)) (complexCoefficient w) n u)).trans ?_
  exact Complex.real_smul

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- The value of a de Rham class is its period. -/
theorem cycleValue_deRhamSingular (z : (chains M).cycles n) (a : ComplexDeRham E M n) :
    cycleValue z (deRhamSingular E M n a) =
      complexDeRhamPeriodEquiv E M n a (cycleClass z) := by
  rw [complexDeRhamPeriodEquiv_apply]
  have h : deRhamSingular E M n a =
      toSingular M n (toComplexValues M n 1
          (deRhamHom 𝓘(ℝ, E) M n (complexDeRhamParts E M n a).1)) +
        toSingular M n (toComplexValues M n Complex.I
          (deRhamHom 𝓘(ℝ, E) M n (complexDeRhamParts E M n a).2)) :=
    map_add (toSingular M n) _ _
  rw [h, map_add, cycleValue_toSingular, cycleValue_toSingular, mul_one, mul_comm Complex.I]
  rfl

end IndexInterop.ChernWeil
