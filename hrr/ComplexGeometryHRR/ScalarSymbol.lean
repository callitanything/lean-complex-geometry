/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Adapted from the internal steps of principalSymbol_eq_smul_of_leibniz,
-- GlobalDifferentialOperator.lean, at 687bb244144ef6153199ae953fc63610221267e4.
-- The first-order test itself is exposed. No prior symbol formula is required.
module

public import ComplexGeometryHRR.FirstJetOperator
public import AtiyahSinger.Analysis.GlobalDifferentialOperator
public import AtiyahSinger.Geometry.SmoothSectionEvaluation

@[expose] public section

noncomputable section
open AtiyahSinger Bundle Filter
open scoped ContDiff Manifold Topology

namespace IndexInterop

variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (RealSpace n) M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (Model r) E)] [FiberBundle (Model r) E] [VectorBundle ℂ (Model r) E]
  {F : M → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)]
  [TopologicalSpace (TotalSpace (Model q) F)] [FiberBundle (Model q) F] [VectorBundle ℂ (Model q) F]

theorem coordinate_apply_one {U : Set (EuclideanSpace ℝ (Fin n))}
    (Q : CoordinateDifferentialOperator n r q 1 U)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r))
    (x : EuclideanSpace ℝ (Fin n))
    (hφ : DifferentiableAt ℝ φ x) (hg : DifferentiableAt ℝ g x) (hφx : φ x = 0) :
    Q.apply (fun z ↦ φ z • g z) x =
      -Complex.I • Q.principalSymbol x
        (WithLp.toLp 2 fun j ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) (g x) := by
  -- Only first derivatives of the vanishing scalar remain in the order-one expression.
  have hd : fderiv ℝ (fun z ↦ φ z • g z) x =
      (fderiv ℝ φ x).smulRight (g x) := by
    change fderiv ℝ (φ • g) x = _
    rw [fderiv_smul hφ hg, hφx, zero_smul, zero_add]
  unfold CoordinateDifferentialOperator.apply CoordinateDifferentialOperator.principalSymbol
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, one_smul,
    iteratedFDeriv_zero_apply, hφx, zero_smul, map_zero, Finset.sum_const_zero, zero_add,
    pow_one, iteratedFDeriv_one_apply, hd, ContinuousLinearMap.smulRight_apply,
    Fin.prod_univ_one, sum_apply, smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [map_smul, ContinuousLinearMap.map_smul_of_tower]
  rfl

variable [IsManifold 𝓘(ℝ, RealSpace n) ∞ M]
section
variable [T2Space M]

theorem exists_scalar_jet (x : M)
    (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ φ ∧
      φ x = 0 ∧ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) φ x = ξ := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  let b : SmoothBumpFunction I x := Classical.choice inferInstance
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ξ.comp (mfderiv I I c.symm (c x))
  let φ : M → ℝ := fun y ↦ b y * ℓ (c y - c x)
  have hc := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := I) (n := ∞) (chart_mem_atlas _ x))
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ :=
    b.contMDiff_smul (ℓ.contMDiff.comp_contMDiffOn (hc.sub contMDiffOn_const))
  have heq : φ =ᶠ[𝓝 x] (fun y ↦ ℓ (c y - c x)) := by
    filter_upwards [b.eventuallyEq_one] with y hy
    simp [φ, hy]
  refine ⟨φ, hs, ?_, ?_⟩
  · simp [φ]
  · rw [heq.mfderiv_eq]
    have hchart := mdifferentiable_of_mem_atlas (I := I) (chart_mem_atlas _ x)
    have hcx := hchart.mdifferentiableAt (mem_chart_source _ x)
    change mfderiv I 𝓘(ℝ, ℝ) (ℓ ∘ (fun y ↦ c y - c x)) x = ξ
    erw [mfderiv_comp x (ℓ.contMDiff (n := ∞) |>.contMDiffAt.mdifferentiableAt (by simp))
      (hcx.sub (mdifferentiableAt_const (c := c x))), mfderiv_eq_fderiv, ℓ.fderiv,
      mfderiv_sub hcx (mdifferentiableAt_const (c := c x)), mfderiv_const, sub_zero]
    dsimp only [ℓ]
    change (ξ.comp (mfderiv I I c.symm (c x))).comp (mfderiv I I c x) = ξ
    erw [ContinuousLinearMap.comp_assoc, hchart.symm_comp_deriv (mem_chart_source _ x)]
    exact ContinuousLinearMap.comp_id ξ

end

theorem coordinate_scalar_evaluation
    (P : DifferentialOperator (n := n) (r := r) (q := q) E F 1)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ)
    (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφx : φ x = 0) (hφd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) φ x = ξ)
    (s t : smoothSections (n := n) (r := r) E)
    (ht : ∀ y, t.val y = (φ y : ℂ) • s.val y)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (e : Trivialization (EuclideanSpace ℂ (Fin r))
      (π (EuclideanSpace ℂ (Fin r)) E)) [MemTrivializationAtlas e]
    (f : Trivialization (EuclideanSpace ℂ (Fin q))
      (π (EuclideanSpace ℂ (Fin q)) F)) [MemTrivializationAtlas f]
    (U : Set M) (Q : CoordinateDifferentialOperator n r q 1 (c '' U))
    (hQ : HasCoordinateExpression E F 1 P.toLinearMap c e f U Q) (hxU : x ∈ U) :
    f.linearMapAt ℂ x ((P.toLinearMap t).val x) =
      -Complex.I •
        Q.principalSymbol (c x) (covectorInChart c x ξ) (e.linearMapAt ℂ x (s.val x)) := by
  have hx := hQ.1 hxU
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := φ ∘ c.symm
  let g := sectionInChart E c e s.val
  have hcsm := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (n := ∞) hc) (c.map_source hx.1.1)
  have hψ : ContDiffAt ℝ ∞ ψ (c x) :=
    (hφ.contMDiffAt.comp (c x) hcsm).contDiffAt
  have hg := section_smooth E c hc e s x hx.1.1 hx.1.2
  have hψx : ψ (c x) = 0 := by simp [ψ, c.left_inv hx.1.1, hφx]
  have hcoords : sectionInChart E c e t.val =ᶠ[𝓝 (c x)]
      (fun z ↦ ψ z • g z) := by
    filter_upwards [(c.tendsto_symm hx.1.1).eventually
      (e.open_baseSet.mem_nhds hx.1.2)] with z hz
    dsimp only [sectionInChart, ψ, g, Function.comp_apply]
    rw [ht]
    change (e.linearEquivAt ℂ (c.symm z) hz) ((φ (c.symm z) : ℂ) •
      s.val (c.symm z)) = _
    rw [map_smul, Complex.coe_smul]
    rfl
  have happly : Q.apply (sectionInChart E c e t.val) (c x) =
      Q.apply (fun z ↦ ψ z • g z) (c x) := by
    simp only [CoordinateDifferentialOperator.apply]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro α _
    rw [(hcoords.iteratedFDeriv ℝ k.val).eq_of_nhds]
  have hdψ : fderiv ℝ ψ (c x) =
      ξ.comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c.symm (c x)) := by
    have hchain := mfderiv_comp (c x) (hφ.contMDiffAt.mdifferentiableAt (by simp))
      (hcsm.mdifferentiableAt (by simp))
    dsimp only [ψ]
    have hleft : c.symm (c x) = x := c.left_inv hx.1.1
    erw [hleft, hφd] at hchain
    rw [mfderiv_eq_fderiv] at hchain
    exact hchain
  have hcov : (WithLp.toLp 2 fun j ↦ fderiv ℝ ψ (c x)
      (EuclideanSpace.single j 1)) = covectorInChart c x ξ := by
    rw [hdψ]
    rfl
  simp only [f.coe_linearMapAt_of_mem hx.2]
  rw [hQ.2 t x hxU, happly,
    coordinate_apply_one Q ψ g (c x) (hψ.differentiableAt (by simp))
      (hg.differentiableAt (by simp)) hψx, hcov]
  congr 1
  dsimp only [g, sectionInChart]
  rw [c.left_inv hx.1.1, e.coe_linearMapAt_of_mem hx.1.2]

variable [T2Space M] [SecondCountableTopology M]
  [IsSmoothComplexBundle (n := n) (r := r) E]
  [IsSmoothComplexBundle (n := n) (r := q) F]

/-- Apply a first-order symbol to the value of an actual smooth section. -/
theorem symbol_applied
    (P : DifferentialOperator (n := n) (r := r) (q := q) E F 1)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ)
    (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφx : φ x = 0) (hφd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) φ x = ξ)
    (s t : smoothSections (n := n) (r := r) E)
    (ht : ∀ y, t.val y = (φ y : ℂ) • s.val y) :
    P.principalSymbol x ξ (s.val x) = Complex.I • (P.toLinearMap t).val x := by
  classical
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  let e := trivializationAt (EuclideanSpace ℂ (Fin r)) E x
  let f := trivializationAt (EuclideanSpace ℂ (Fin q)) F x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  have hf : x ∈ f.baseSet := mem_baseSet_trivializationAt _ _ x
  obtain ⟨U, hU, hxU, Q, hQ⟩ := P.isDifferentialOperator c (chart_mem_atlas _ x)
    e f x ⟨⟨mem_chart_source _ x, he⟩, hf⟩
  have htest := coordinate_scalar_evaluation P x ξ φ hφ hφx hφd s t ht
    c (chart_mem_atlas _ x) e f U Q hQ hxU
  have hsymbol := LinearMap.congr_fun
    (P.hasPrincipalSymbol c (chart_mem_atlas _ x) e f U hU Q hQ x hxU ξ) (s.val x)
  change f.linearMapAt ℂ x (P.principalSymbol x ξ (s.val x)) =
    Q.principalSymbol (c x) (covectorInChart c x ξ) (e.linearMapAt ℂ x (s.val x)) at hsymbol
  rw [← hsymbol] at htest
  -- Multiplication by +i cancels the coordinate convention -i, in the same output fiber.
  have hcoord := congrArg (fun w ↦ Complex.I • w) htest
  simp only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at hcoord
  apply (f.linearEquivAt ℂ x hf).injective
  simpa only [Trivialization.linearEquivAt_apply, f.coe_linearMapAt_of_mem hf,
    LinearMap.smul_apply, map_smul] using hcoord.symm

/-- One scalar for the entire fiber. Each input vector can be evaluated using
a smooth section and a genuine scalar multiple of that section. -/
theorem principal_symbol_scalar_evaluation
    (P : DifferentialOperator (n := n) (r := r) (q := q) E F 1)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, RealSpace n) x →L[ℝ] ℝ) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, RealSpace n) 𝓘(ℝ, ℝ) ∞ φ ∧ φ x = 0 ∧
      mfderiv 𝓘(ℝ, RealSpace n) 𝓘(ℝ, ℝ) φ x = ξ ∧
      ∀ v : E x, ∃ s t : smoothSections (n := n) (r := r) E,
        s.val x = v ∧ (∀ y, t.val y = (φ y : ℂ) • s.val y) ∧
        P.principalSymbol x ξ v = Complex.I • (P.toLinearMap t).val x := by
  obtain ⟨φ, hφ, hz, hd⟩ := exists_scalar_jet x ξ
  refine ⟨φ, hφ, hz, hd, fun v ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_smoothSection_apply_eq (n := n) (r := r) (E := E) x v
  let u : scalars n M := ⟨Complex.ofReal ∘ φ, Complex.ofRealCLM.contMDiff.comp hφ⟩
  refine ⟨s, action E s u, hs, fun _ ↦ rfl, ?_⟩
  rw [← hs]
  exact symbol_applied P x ξ φ hφ hz hd s _ (fun _ ↦ rfl)


end IndexInterop
