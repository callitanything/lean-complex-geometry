module

public import ComplexGeometryHRR.ChernWeil.ComplexCohomology
public import ComplexGeometryHRR.ChernWeil.IdempotentClass
public import ComplexGeometryHRR.ChernWeil.ProjectiveDegreeTwo
public import AtiyahSinger.Analysis.SmoothIdempotentCorrection
public import TauCeti.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# The Chern–Weil class of a line is a multiple of the first Chern class

The class of the curvature form of a smooth family of lines in a fixed space is pulled back from
projective space. There it is a multiple of the first Chern class of the tautological line.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular AtiyahSinger AtiyahSinger.ComplexBundle
open TopologicalSpace
open scoped Manifold ContDiff

section Functions

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {B : Type} [NormedRing B] [NormedAlgebra ℝ B]

theorem ofFunction_val (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, B), B⟯) (x : M)
    (v : Fin 0 → TangentSpace 𝓘(ℝ, E) x) : (SmoothForm.ofFunction g).val x v = g x := by
  rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]

theorem ofFunction_mul (g h k : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, B), B⟯) (hk : ∀ x, g x * h x = k x) :
    mulForm (SmoothForm.ofFunction g) (SmoothForm.ofFunction h) = SmoothForm.ofFunction k := by
  apply Subtype.ext
  ext x v
  rw [mulForm_zero_right_apply, ofFunction_val, ofFunction_val, ofFunction_val, hk]

/-- A function with idempotent values gives an idempotent form of degree zero. -/
theorem mulForm_ofFunction {g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, B), B⟯} (h : ∀ x, g x * g x = g x) :
    mulForm (SmoothForm.ofFunction g) (SmoothForm.ofFunction g) = SmoothForm.ofFunction g :=
  ofFunction_mul g g g h

theorem pullback_ofFunction {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, E), M⟯) (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, B), B⟯) :
    SmoothForm.mpullback f f.contMDiff (SmoothForm.ofFunction g) =
      SmoothForm.ofFunction (g.comp f) := by
  apply Subtype.ext
  ext x v
  rw [SmoothForm.mpullback_apply, SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]
  rfl

end Functions

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The endomorphisms of a finite-dimensional space, as an algebra. -/
abbrev End := V →L[ℂ] V

/-- The trace as a continuous linear map. -/
def endTrace : End V →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ V) ∘ₗ ContinuousLinearMap.coeLM ℂ)

theorem endTrace_apply (a : End V) : endTrace V a = LinearMap.trace ℂ V a := rfl

theorem endTrace_mul_comm (a b : End V) : endTrace V (a * b) = endTrace V (b * a) :=
  LinearMap.trace_mul_comm ℂ (a : V →ₗ[ℂ] V) (b : V →ₗ[ℂ] V)

/-- The trace as a real linear map. -/
def realTrace : End V →L[ℝ] ℂ := (endTrace V).restrictScalars ℝ

variable {V} in
theorem realTrace_mul_comm (a b : End V) : realTrace V (a * b) = realTrace V (b * a) :=
  endTrace_mul_comm V a b

section Line

variable {V} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- The class of `(i/2π) tr (p F)` for a smooth function `p` with idempotent values, where `F` is
the curvature of `2p dp - dp`. -/
def firstTraceClass (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯) (h : ∀ x, g x * g x = g x) :
    singularCohomology ℂ M 2 :=
  deRhamSingular E M 2 ((Complex.I / (2 * Real.pi)) •
    traceClass (endTrace V) (endTrace_mul_comm V) (mulForm_ofFunction h) 1)

/-- The class is natural for smooth maps. -/
theorem firstTraceClass_comp {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [T2Space N] [SigmaCompactSpace N] (f : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, E), M⟯)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯) (h : ∀ x, g x * g x = g x) :
    firstTraceClass (g.comp f) (fun x ↦ h (f x)) =
      singularCohomologyPullback ℂ ⟨f, f.contMDiff.continuous⟩ 2 (firstTraceClass g h) := by
  have ht : traceClass (endTrace V) (endTrace_mul_comm V)
        (mulForm_ofFunction (g := g.comp f) fun x ↦ h (f x)) 1 =
      complexDeRhamPullback f.contMDiff (2 * 1)
        (traceClass (endTrace V) (endTrace_mul_comm V) (mulForm_ofFunction h) 1) := by
    rw [pullback_traceClass]
    congr 1
    exact (pullback_ofFunction f g).symm
  refine Eq.trans ?_ (deRhamSingular_pullback f.contMDiff ((Complex.I / (2 * Real.pi)) •
    traceClass (endTrace V) (endTrace_mul_comm V) (mulForm_ofFunction h) 1))
  exact congrArg (deRhamSingular F N 2) ((congrArg (_ • ·) ht).trans (map_smul _ _ _).symm)

end Line

/-- The open set of operators that are close to idempotents. -/
def nearIdempotents : Opens (End V) :=
  ⟨{a | ‖(4 : ℝ) • (a * a - a)‖ < 1}, isOpen_lt (by fun_prop) continuous_const⟩

/-- The smooth retraction to the idempotents. -/
def nearRetraction : C^∞⟮𝓘(ℝ, End V), nearIdempotents V; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun a ↦ idempotentCorrection a.val, fun a ↦ by
    have h : ContMDiffAt 𝓘(ℝ, End V) 𝓘(ℝ, End V) ∞ idempotentCorrection a.val :=
      (contDiffAt_idempotentCorrection _ a.property).contMDiffAt
    exact h.comp a contMDiff_subtypeVal.contMDiffAt⟩

theorem nearRetraction_idempotent (a : nearIdempotents V) :
    nearRetraction V a * nearRetraction V a = nearRetraction V a :=
  isIdempotentElem_idempotentCorrection _ a.property

local notation "ℙV" => HermitianProjectiveSpace V InnerProductSpace.toCore

/-- Projections onto lines as points of the open set. -/
def projectiveInclusion : C(ℙV, nearIdempotents V) :=
  ⟨fun P ↦ ⟨P.val, by
    have h : P.val * P.val = P.val := P.property.1
    change ‖(4 : ℝ) • (P.val * P.val - P.val)‖ < 1
    rw [h, sub_self, smul_zero, norm_zero]
    exact zero_lt_one⟩, by fun_prop⟩

instance : SigmaCompactSpace (nearIdempotents V) :=
  TauCeti.Manifold.sigmaCompactSpace_opens 𝓘(ℝ, End V) _

/-- The class of the curvature form of a family of lines is a fixed multiple of the first Chern
class of the tautological line. -/
theorem exists_firstTraceClass_eq (hV : 2 ≤ Module.finrank ℂ V) : ∃ z : ℂ,
    singularCohomologyPullback ℂ (projectiveInclusion V) 2
      (firstTraceClass (nearRetraction V) (nearRetraction_idempotent V)) =
        z • complexClass (HermitianProjectiveSpace.tautologicalChernRoot V) ∧
    ∀ {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
      [SigmaCompactSpace M] (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯)
      (h : ∀ x, g x * g x = g x) (q : C(M, ℙV)) (_ : ∀ x, (q x).val = g x),
      firstTraceClass g h = z • singularCohomologyPullback ℂ q 2
        (complexClass (HermitianProjectiveSpace.tautologicalChernRoot V)) := by
  obtain ⟨z, hz⟩ := exists_smul_tautological ℂ V hV (singularCohomologyPullback ℂ
    (projectiveInclusion V) 2 (firstTraceClass (nearRetraction V) (nearRetraction_idempotent V)))
  refine ⟨z, hz, fun g h q hq ↦ ?_⟩
  let f : C^∞⟮𝓘(ℝ, _), _; 𝓘(ℝ, End V), nearIdempotents V⟯ :=
    ⟨fun x ↦ (projectiveInclusion V (q x)), (ContMDiff.subtypeVal_comp_iff _ _).mp
      (g.contMDiff.congr fun x ↦ hq x)⟩
  have hf : (nearRetraction V).comp f = g := by
    ext1 x
    have hi : idempotentCorrection (q x).val = (q x).val :=
      idempotentCorrection_eq _ (q x).property.1
    exact hi.trans (hq x)
  have hc := firstTraceClass_comp f (nearRetraction V) (nearRetraction_idempotent V)
  have he : firstTraceClass g h = firstTraceClass ((nearRetraction V).comp f)
      (fun x ↦ nearRetraction_idempotent V (f x)) := by
    congr 1
    exact hf.symm
  have hz' : singularCohomologyPullback ℂ (projectiveInclusion V) 2
      (firstTraceClass (nearRetraction V) (nearRetraction_idempotent V)) =
        z • complexClass (HermitianProjectiveSpace.tautologicalChernRoot V) := hz
  rw [he, hc, ← map_smul, ← hz', pullback_comp_apply]
  rfl

end IndexInterop.ChernWeil
