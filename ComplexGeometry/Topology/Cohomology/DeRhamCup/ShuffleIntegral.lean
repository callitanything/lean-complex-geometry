module

public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ChainFunctional
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.FlatForm
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ShufflePair
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The integral over a product of two simplices

The shuffle chain of two simplices triangulates their product. The integral over it of the
exterior product of a form of top degree on each factor is the product of the two
integrals. The proof lowers the degree by the Poincaré lemma and Stokes' theorem and does not
compute the triangulation.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial SSet
open TauCeti MeasureTheory ContinuousAlternatingMap

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Stokes' theorem for the product of two pulled back forms. -/
theorem sum_faces_flatWedgeIntegral {P Q k l n : ℕ} (h : k + l = n) {φ : FlatForm P k}
    {ψ : FlatForm Q l} (hφ : ContDiffOn ℝ 1 φ (fullSimplex P))
    (hψ : ContDiffOn ℝ 1 ψ (fullSimplex Q)) (a : Fin (n + 2) → Fin (P + 1))
    (b : Fin (n + 2) → Fin (Q + 1)) :
    ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) *
        flatWedgeIntegral h φ ψ (a ∘ j.succAbove) (b ∘ j.succAbove) =
      flatWedgeIntegral (by omega : k + 1 + l = n + 1) (extDerivWithin φ (fullSimplex P)) ψ a b +
        (-1 : ℝ) ^ k * flatWedgeIntegral (by omega : k + (l + 1) = n + 1) φ
          (extDerivWithin ψ (fullSimplex Q)) a b := by
  subst h
  let ω : FlatForm (k + l + 1) (k + l) := fun y ↦
    wedge (vertexPullback a φ y) (vertexPullback b ψ y)
  have hω : ContDiffOn ℝ 1 ω (fullSimplex (k + l + 1)) :=
    contDiffOn_wedge (r := 1) (contDiffOn_vertexPullback a hφ) (contDiffOn_vertexPullback b hψ)
  have hs := hω.integral_extDerivWithin_fullSimplex
  have hface (j : Fin (k + l + 2)) (y : 𝔼 (k + l)) :
      ω (simplexMapAmbient j.succAbove y)
        (fun i ↦ (simplexMapAmbient j.succAbove).contLinear (EuclideanSpace.single i 1)) =
      wedge (vertexPullback (a ∘ j.succAbove) φ y) (vertexPullback (b ∘ j.succAbove) ψ y)
        fun i ↦ EuclideanSpace.single i 1 := by
    rw [vertexPullback_comp, vertexPullback_comp]
    exact (wedge_compContinuousLinearMap _ _ _ _).symm
  simp only [hface, smul_eq_mul] at hs
  refine Eq.trans ?_ (hs.symm.trans ?_)
  · rfl
  have hd : ∫ x in fullSimplex (k + l + 1), extDerivWithin ω (fullSimplex (k + l + 1)) x
      (fun i ↦ EuclideanSpace.single i 1) = ∫ x in fullSimplex (k + l + 1),
        (wedge (vertexPullback a (extDerivWithin φ (fullSimplex P)) x) (vertexPullback b ψ x)
          (fun i ↦ EuclideanSpace.single (Fin.cast (by omega) i) 1) +
        (-1 : ℝ) ^ k * wedge (vertexPullback a φ x)
          (vertexPullback b (extDerivWithin ψ (fullSimplex Q)) x)
          (fun i ↦ EuclideanSpace.single (Fin.cast (by omega) i) 1)) :=
    setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun x hx ↦
      extDerivWithin_wedge_vertexPullback hφ hψ a b hx _
  rw [hd, integral_add, integral_const_mul]
  · rfl
  · exact integrableOn_wedge_vertexPullback (continuousOn_extDerivWithin hφ) hψ.continuousOn _ _ _
  · exact (integrableOn_wedge_vertexPullback hφ.continuousOn
      (continuousOn_extDerivWithin hψ) _ _ _).const_mul _

/-- The integral of the product of two forms over a simplex of `Δ[P] ⊗ Δ[Q]`. -/
def wedgeValue {P Q k l n : ℕ} (h : k + l = n) (φ : FlatForm P k) (ψ : FlatForm Q l)
    (z : ((Δ[P] : SSet.{0}) ⊗ Δ[Q] : SSet.{0}) _⦋n⦌) : ℝ :=
  flatWedgeIntegral h φ ψ (fun i ↦ z.1 i) (fun i ↦ z.2 i)

private theorem sum_faces_wedgeValue {P Q k l n : ℕ} (h : k + l = n) {φ : FlatForm P k}
    {ψ : FlatForm Q l} (hφ : ContDiffOn ℝ 1 φ (fullSimplex P))
    (hψ : ContDiffOn ℝ 1 ψ (fullSimplex Q))
    (z : ((Δ[P] : SSet.{0}) ⊗ Δ[Q] : SSet.{0}) _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) *
        wedgeValue h φ ψ (((Δ[P] : SSet.{0}) ⊗ Δ[Q]).δ j z) =
      wedgeValue (by omega : k + 1 + l = n + 1) (extDerivWithin φ (fullSimplex P)) ψ z +
        (-1 : ℝ) ^ k * wedgeValue (by omega : k + (l + 1) = n + 1) φ
          (extDerivWithin ψ (fullSimplex Q)) z :=
  sum_faces_flatWedgeIntegral h hφ hψ _ _

variable {R S U : ModuleCat.{0} ℝ} (m : R ⊗ S ⟶ U)

/-- The value of the product of two forms on the shuffle chain of two simplices of `Δ[P]` and
`Δ[Q]`. -/
def shuffleValue {P Q k l n p q : ℕ} (h : k + l = n) (h' : p + q = n) (φ : FlatForm P k)
    (ψ : FlatForm Q l) (x : (Δ[P] : SSet.{0}) _⦋p⦌) (y : (Δ[Q] : SSet.{0}) _⦋q⦌) : R ⊗ S ⟶ U :=
  shufflePair R S n h' x y ≫ chainFunctional m (wedgeValue h φ ψ)

/-- The value on a pair of simplices of standard simplices is the value of the pulled back forms on
the fundamental simplices. -/
theorem shuffleValue_pullback {P Q k l n p q : ℕ} (h : k + l = n) (h' : p + q = n)
    (φ : FlatForm P k) (ψ : FlatForm Q l) (x : ⦋p⦌ ⟶ ⦋P⦌) (y : ⦋q⦌ ⟶ ⦋Q⦌) :
    shuffleValue m h h' φ ψ (SSet.stdSimplex.objEquiv.symm x) (SSet.stdSimplex.objEquiv.symm y) =
      shuffleValue m h h' (vertexPullback x.toOrderHom φ) (vertexPullback y.toOrderHom ψ)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) := by
  have hx (P' p' : ℕ) (z : ⦋p'⦌ ⟶ ⦋P'⦌) : (SSet.stdSimplex.{0}.map z).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p'⦌)) = SSet.stdSimplex.objEquiv.symm z := by
    apply SSet.stdSimplex.objEquiv.injective
    exact Category.id_comp z
  have hn := shufflePair_map R S (SSet.stdSimplex.{0}.map x) (SSet.stdSimplex.{0}.map y) n h'
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌))
  rw [hx, hx] at hn
  rw [shuffleValue, ← hn, Category.assoc, map_chainFunctional, shuffleValue]
  congr 2
  funext z
  change ∫ _ in _, _ = ∫ _ in _, _
  rw [← vertexPullback_comp, ← vertexPullback_comp]
  rfl

theorem shuffleValue_eq_zero_left {P Q k l n p q : ℕ} (h : k + l = n) (h' : p + q = n)
    (hk : p < k) (φ : FlatForm P k) (ψ : FlatForm Q l) (x : ⦋p⦌ ⟶ ⦋P⦌) (y : ⦋q⦌ ⟶ ⦋Q⦌) :
    shuffleValue m h h' φ ψ (SSet.stdSimplex.objEquiv.symm x)
      (SSet.stdSimplex.objEquiv.symm y) = 0 := by
  rw [shuffleValue_pullback, shuffleValue]
  refine Eq.trans (congrArg _ ?_) comp_zero
  refine Eq.trans (congrArg _ (funext fun z ↦ ?_)) (chainFunctional_zero m)
  have h0 : vertexPullback x.toOrderHom φ = 0 := funext fun u ↦ flatForm_eq_zero hk _ u
  have h1 (a : Fin (n + 1) → Fin (p + 1)) (u : 𝔼 n) :
      vertexPullback a (0 : FlatForm p k) u = 0 := rfl
  simp [wedgeValue, flatWedgeIntegral, h0, h1, wedge_def]

theorem shuffleValue_eq_zero_right {P Q k l n p q : ℕ} (h : k + l = n) (h' : p + q = n)
    (hl : q < l) (φ : FlatForm P k) (ψ : FlatForm Q l) (x : ⦋p⦌ ⟶ ⦋P⦌) (y : ⦋q⦌ ⟶ ⦋Q⦌) :
    shuffleValue m h h' φ ψ (SSet.stdSimplex.objEquiv.symm x)
      (SSet.stdSimplex.objEquiv.symm y) = 0 := by
  rw [shuffleValue_pullback, shuffleValue]
  refine Eq.trans (congrArg _ ?_) comp_zero
  refine Eq.trans (congrArg _ (funext fun z ↦ ?_)) (chainFunctional_zero m)
  have h0 : vertexPullback y.toOrderHom ψ = 0 := funext fun u ↦ flatForm_eq_zero hl _ u
  have h1 (a : Fin (n + 1) → Fin (q + 1)) (u : 𝔼 n) :
      vertexPullback a (0 : FlatForm q l) u = 0 := rfl
  simp [wedgeValue, flatWedgeIntegral, h0, h1, wedge_def]

private theorem wedgeValue_congr {P Q k l n : ℕ} (h : k + l = n) {φ φ' : FlatForm P k}
    {ψ ψ' : FlatForm Q l} (hφ : ∀ x ∈ fullSimplex P, φ x = φ' x)
    (hψ : ∀ x ∈ fullSimplex Q, ψ x = ψ' x) : wedgeValue h φ ψ = wedgeValue h φ' ψ' := by
  funext z
  refine setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun x hx ↦ ?_
  simp only [vertexPullback, hφ _ (mapsTo_simplexMapAmbient _ hx),
    hψ _ (mapsTo_simplexMapAmbient _ hx)]

/-- Stokes' theorem on a shuffle chain. -/
theorem shuffleValue_stokes {P Q k l n p q : ℕ} (h : k + l = n) (h' : p + q = n + 1)
    {φ : FlatForm P k} {ψ : FlatForm Q l} (hφ : ContDiffOn ℝ 1 φ (fullSimplex P))
    (hψ : ContDiffOn ℝ 1 ψ (fullSimplex Q)) (x : (Δ[P] : SSet.{0}) _⦋p⦌)
    (y : (Δ[Q] : SSet.{0}) _⦋q⦌) :
    (shufflePair R S (n + 1) h' x y ≫
      (((Δ[P] : SSet.{0}) ⊗ Δ[Q]).chainComplex (R ⊗ S)).d (n + 1) n) ≫
        chainFunctional m (wedgeValue h φ ψ) =
      shuffleValue m (by omega : k + 1 + l = n + 1) h' (extDerivWithin φ (fullSimplex P)) ψ x y +
        (-1 : ℝ) ^ k • shuffleValue m (by omega : k + (l + 1) = n + 1) h' φ
          (extDerivWithin ψ (fullSimplex Q)) x y := by
  rw [Category.assoc, d_chainFunctional, shuffleValue, shuffleValue, ← Linear.comp_smul,
    ← Preadditive.comp_add]
  congr 1
  refine SSet.chainComplex_hom_ext fun z ↦ ?_
  rw [Preadditive.comp_add, Linear.comp_smul, ι_chainFunctional, ι_chainFunctional,
    ι_chainFunctional, sum_faces_wedgeValue h hφ hψ z, add_smul, mul_smul]

private theorem δ_objEquiv_symm_id (p : ℕ) (j : Fin (p + 2)) :
    (Δ[p + 1] : SSet.{0}).δ j (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p + 1⦌)) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) := by
  apply SSet.stdSimplex.objEquiv.injective
  exact Category.comp_id (SimplexCategory.δ j)

/-- Stokes' theorem on the standard simplex, for the integral of a primitive. -/
private theorem flatIntegral_eq_sum {p : ℕ} {φ : FlatForm (p + 1) (p + 1)} {α : FlatForm (p + 1) p}
    (hα : ContDiffOn ℝ 1 α (fullSimplex (p + 1)))
    (h : ∀ x ∈ fullSimplex (p + 1), extDerivWithin α (fullSimplex (p + 1)) x = φ x) :
    flatIntegral φ = ∑ j : Fin (p + 2), (-1 : ℝ) ^ (j : ℕ) *
      flatIntegral (vertexPullback (SimplexCategory.δ j).toOrderHom α) := by
  refine Eq.trans ?_ hα.integral_extDerivWithin_fullSimplex
  exact (setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun x hx ↦ by
    simp only [h x hx]).symm

/-- The boundary of a shuffle chain when the forms have the degrees of the faces of the first
simplex. The second form has top degree, so the faces of the second simplex contribute zero. -/
private theorem boundary_left {p q n : ℕ} (h : p + q = n) (h' : p + 1 + q = n + 1)
    (α : FlatForm (p + 1) p) (ψ : FlatForm q q) :
    (shufflePair R S (n + 1) h' (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p + 1⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) ≫
        (((Δ[p + 1] : SSet.{0}) ⊗ Δ[q]).chainComplex (R ⊗ S)).d (n + 1) n) ≫
          chainFunctional m (wedgeValue h α ψ) =
      ∑ j : Fin (p + 2), (-1 : ℝ) ^ (j : ℕ) • shuffleValue m h h
        (vertexPullback (SimplexCategory.δ j).toOrderHom α) ψ
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) := by
  have hz (j : ℕ) (f : R ⊗ S ⟶ U) : ((-1 : ℤ) ^ j) • f = ((-1 : ℝ) ^ j) • f := by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    norm_num
  have hface (j : Fin (p + 2)) : shufflePair R S n h
      ((Δ[p + 1] : SSet.{0}).δ j (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p + 1⦌)))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) ≫ chainFunctional m (wedgeValue h α ψ) =
      shuffleValue m h h (vertexPullback (SimplexCategory.δ j).toOrderHom α) ψ
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) := by
    rw [δ_objEquiv_symm_id]
    refine (shuffleValue_pullback m h h α ψ (SimplexCategory.δ j) (𝟙 _)).trans ?_
    exact congrArg (fun θ ↦ shuffleValue m h h _ θ _ _) (vertexPullback_id ψ)
  cases q with
  | zero =>
    rw [shufflePair_d_succ_zero, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Preadditive.zsmul_comp, hface, hz]
  | succ q =>
    rw [shufflePair_d_succ_succ, Preadditive.add_comp, Preadditive.sum_comp,
      Preadditive.zsmul_comp, Preadditive.sum_comp]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      (Eq.trans (congrArg _ (Finset.sum_eq_zero fun j _ ↦ ?_)) (smul_zero _))).trans (add_zero _)
    · rw [Preadditive.zsmul_comp, hface, hz]
    · rw [Preadditive.zsmul_comp, δ_objEquiv_symm_id]
      refine Eq.trans (congrArg _ (shuffleValue_eq_zero_right m h _ (Nat.lt_succ_self q) α ψ (𝟙 _)
        (SimplexCategory.δ j))) (smul_zero _)

/-- The boundary of the shuffle chain of a vertex and a simplex. -/
private theorem boundary_right {q n : ℕ} (h : 0 + q = n) (h' : 0 + (q + 1) = n + 1)
    (φ : FlatForm 0 0) (β : FlatForm (q + 1) q) :
    (shufflePair R S (n + 1) h' (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌)) ≫
        (((Δ[0] : SSet.{0}) ⊗ Δ[q + 1]).chainComplex (R ⊗ S)).d (n + 1) n) ≫
          chainFunctional m (wedgeValue h φ β) =
      ∑ j : Fin (q + 2), (-1 : ℝ) ^ (j : ℕ) • shuffleValue m h h φ
        (vertexPullback (SimplexCategory.δ j).toOrderHom β)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) := by
  rw [shufflePair_d_zero_succ, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Preadditive.zsmul_comp, δ_objEquiv_symm_id, ← Int.cast_smul_eq_zsmul ℝ]
  refine congrArg₂ (· • ·) (by norm_num) ?_
  refine (shuffleValue_pullback m h h φ β (𝟙 _) (SimplexCategory.δ j)).trans ?_
  exact congrArg (fun θ ↦ shuffleValue m h h θ _ _ _) (vertexPullback_id φ)

/-- **The integral over the shuffle chain of a product of two forms of top degree is the product
of the two integrals.** -/
theorem shuffleValue_eq {p q : ℕ} : ∀ (n : ℕ) (h : p + q = n) {φ : FlatForm p p} {ψ : FlatForm q q}
    (_ : ContDiffOn ℝ 1 φ (fullSimplex p)) (_ : ContDiffOn ℝ 1 ψ (fullSimplex q)),
    shuffleValue m h h φ ψ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) = (flatIntegral φ * flatIntegral ψ) • m := by
  induction p with
  | zero =>
    induction q with
    | zero =>
      intro n h φ ψ _ _
      obtain rfl : n = 0 := by omega
      rw [shuffleValue, shufflePair, Category.assoc, Category.assoc,
        ← Category.assoc _ _ (chainFunctional _ _), ← Category.assoc _ _ (chainFunctional _ _),
        ιChainComplex_tensorHom_ιChainComplex_shuffle_f_zero, ι_chainFunctional]
      refine congrArg (· • m) ?_
      have hv (F : (𝔼 0) → ℝ) : ∫ x in fullSimplex 0, F x = F 0 := by
        rw [fullSimplex_zero_eq_univ, Measure.restrict_univ, integral_unique]
        have hm : (volume : Measure (𝔼 0)) = Measure.dirac 0 :=
          volume_euclideanSpace_eq_dirac (Fin 0)
        rw [hm, measureReal_def, Measure.dirac_apply_of_mem (Set.mem_univ _), ENNReal.toReal_one,
          one_smul]
        exact congrArg F (Subsingleton.elim _ _)
      rw [wedgeValue, flatWedgeIntegral, flatIntegral, flatIntegral, hv, hv, hv, wedge_def,
        pairedWedge_apply_zero_left]
      have hp (ω : FlatForm 0 0) (a : Fin 1 → Fin 1) (x : 𝔼 0) (u v : Fin 0 → 𝔼 0) :
          vertexPullback a ω x u = ω 0 v := by
        rw [vertexPullback, Subsingleton.elim (simplexMapAmbient a x) 0,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        exact congrArg _ (Subsingleton.elim _ _)
      exact congrArg₂ (· * ·) (hp φ _ _ _ _) (hp ψ _ _ _ _)
    | succ q ih =>
      intro n h φ ψ hφ hψ
      obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨q, by omega⟩
      obtain ⟨β, hβ, hd⟩ := FlatForm.exists_primitive hψ
      have hn : 0 + q = n := by omega
      have hs := shuffleValue_stokes m (R := R) (S := S) hn h hφ hβ
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌))
      rw [shuffleValue_eq_zero_left m _ h (by omega) _ β (𝟙 _) (𝟙 _), zero_add, pow_zero, one_smul,
        boundary_right m hn h] at hs
      refine Eq.trans ?_ (hs.symm.trans ?_)
      · rw [shuffleValue, shuffleValue, wedgeValue_congr h (fun _ _ ↦ rfl) hd]
      · simp only [ih n hn hφ ((contDiffOn_vertexPullback (r := 1) _ hβ)), smul_smul]
        rw [← Finset.sum_smul, flatIntegral_eq_sum hβ hd, Finset.mul_sum]
        exact congrArg (· • m) (Finset.sum_congr rfl fun j _ ↦ by ring)
  | succ p ih =>
    intro n h φ ψ hφ hψ
    obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨p + q, by omega⟩
    obtain ⟨α, hα, hd⟩ := FlatForm.exists_primitive hφ
    have hn : p + q = n := by omega
    have hs := shuffleValue_stokes m (R := R) (S := S) hn h hα hψ
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p + 1⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌))
    rw [shuffleValue_eq_zero_right m _ h (by omega) α _ (𝟙 _) (𝟙 _), smul_zero, add_zero,
      boundary_left m hn h] at hs
    refine Eq.trans ?_ (hs.symm.trans ?_)
    · rw [shuffleValue, shuffleValue, wedgeValue_congr h hd fun _ _ ↦ rfl]
    · simp only [ih n hn ((contDiffOn_vertexPullback (r := 1) _ hα)) hψ, smul_smul]
      rw [← Finset.sum_smul, flatIntegral_eq_sum hα hd, Finset.sum_mul]
      exact congrArg (· • m) (Finset.sum_congr rfl fun j _ ↦ by ring)

end ComplexGeometry.Singular
