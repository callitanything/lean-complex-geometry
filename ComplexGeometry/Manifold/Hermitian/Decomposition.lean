module

import ComplexGeometry.Manifold.Hermitian.BundleCoordinatesInternal
public import ComplexGeometry.Manifold.Hermitian.Coordinates
public import ANNS.ChapterIII.CompactDolbeaultHodge
public import ANNS.ChapterIII.BundleBaseChange
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Differential

/-!
# The orthogonal decomposition of forms on a compact Hermitian manifold

On a compact complex manifold with a Hermitian metric, the forms of type `(p, q)` are the orthogonal
direct sum of the harmonic forms, the image of `∂̄` and the image of its formal adjoint. The inner
product is the integral of the pointwise inner product of the vendored coordinate theory, for the
linear coordinates `modelCoordinates E` on the model space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open FormComparison
open scoped Manifold ContDiff ComplexConjugate ComplexOrder TauCeti.ComplexManifold

/-- A Hermitian metric on the trivial line in the fixed model atlas. -/
abbrev ScalarLineMetric (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] :=
  (HolBundle.Line.trivial (coordinateAtlas E M (modelCoordinates E))).data.Metric

section ScalarMetric

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

theorem localFrame_read (x : M) (v : H 1) :
    ((trivialData E M 𝐞).localFrame ()).read x v = v := by
  refine ((trivialData E M 𝐞).read_localFrame (i := ()) (Set.mem_univ x) v).trans ?_
  change (ProductBundle.bundle (coordinateAtlas E M 𝐞) 1).read () x v = v
  rw [ProductBundle.read]
  rfl

variable (E M) in
/-- The constant metric of the trivial line bundle. -/
def constantMetric : ScalarLineMetric E M where
  form _ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun u v : H 1 ↦ u 0 * conj (v 0))
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun u v w ↦ by change u 0 * conj (v 0 + w 0) = _; rw [map_add, mul_add])
    (fun c u v ↦ by
      change u 0 * conj (c * v 0) = conj c * (u 0 * conj (v 0))
      rw [map_mul]; ring)
  symm _ u v := by
    change u 0 * conj (v 0) = conj (v 0 * conj (u 0))
    rw [map_mul, Complex.conj_conj, mul_comm]
  pos _ u hu := by
    have h : u 0 ≠ 0 := fun h₀ ↦ hu (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h₀)
    change 0 < u 0 * conj (u 0)
    rw [Complex.mul_conj]
    exact_mod_cast Complex.normSq_pos.mpr h
  smooth a i j := by
    intro z hz
    let b := pointDisplay 𝐞 (a.e.symm z)
    have hb : a.e.symm z ∈ b.base := mem_pointDisplay 𝐞 (mem_chart_source E _)
    have hc (i) : ContDiffAt ℝ ∞ (b.coefficient a 0 i ∘ a.e.symm) z :=
      (a.analytic hz (b.coefficient_good a 0 i hb (a.from_domain hz))).contDiffAt.restrict_scalars ℝ
    refine ((hc i).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (hc j))).contDiffWithinAt.congr
      (fun y _ ↦ ?_) ?_ <;>
    · have hr (y : M) (i : Fin 1) : a.basisVector y i 0 = b.coefficient a 0 i y :=
        (congrFun (localFrame_read y _) 0).symm
      change a.basisVector _ i 0 * conj (a.basisVector _ j 0) = _
      rw [hr, hr]
      rfl

end ScalarMetric

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

variable (g : HermitianMetric E M) {p q r : ℕ} [CompactSpace M] [T2Space M]

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The `L²` inner product of two forms of type `(p, q)`, for the volume of the metric. It is linear
in `φ` and conjugate-linear in `ψ`. -/
def l2Inner (φ ψ : typedForms E M p q) : ℂ :=
  letI := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  Hodge.l2 g.toFundamental (constantMetric E M)
    ((trivialData E M 𝐞).asMixed ⊤ p q ((formEquiv 𝐞 p q).symm φ))
    ((trivialData E M 𝐞).asMixed ⊤ p q ((formEquiv 𝐞 p q).symm ψ))

variable (E M p q) in
/-- The operator `∂̄` on forms of type `(p, q)`. -/
def typedDelBar : typedForms E M p q →ₗ[ℂ] typedForms E M p (q + 1) :=
  ((J₀).delBar.domRestrict (typedForms E M p q)).codRestrict _ fun φ ↦ isOfType_delBar φ.property

omit [CompactSpace M] [T2Space M] in
theorem formEquiv_symm_typedDelBar (φ : typedForms E M p q) :
    (formEquiv 𝐞 p (q + 1)).symm (typedDelBar E M p q φ) =
      (trivialData E M 𝐞).dbar ⊤ p q ((formEquiv 𝐞 p q).symm φ) := by
  refine (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext ?_)
  rw [formEquiv_dbar, LinearEquiv.apply_symm_apply]
  rfl

/-- The formal adjoint of `∂̄`. -/
def delBarAdjoint : typedForms E M p (q + 1) →ₗ[ℂ] typedForms E M p q :=
  (formEquiv 𝐞 p q).toLinearMap ∘ₗ Hodge.dagger g.toFundamental (constantMetric E M) p q ∘ₗ
    (formEquiv 𝐞 p (q + 1)).symm.toLinearMap


section Adjoint
variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : Presentation (coordinateAtlas E M (modelCoordinates E)) V r}

omit [T2Space M] in
theorem compact_mixed (v : P.MixedForm ⊤) : Hodge.Compact v :=
  compact_mixed_of_coordinates 𝐞 v

variable [MeasurableSpace M] [BorelSpace M]

/-- The adjoint identity `⟨∂̄u, w⟩ = ⟨u, ∂̄*w⟩` for forms in coordinate displays with values in a
bundle, on a compact Hausdorff complex manifold with its Borel measurable structure. Here `∂̄*` is
`Hodge.dagger G h p q`. -/
theorem l2_dbar (G : Fundamental.Metric (pure E M 𝐞)) (h : P.Metric)
    (u : P.Form ⊤ p q) (w : P.Form ⊤ p (q + 1)) :
    Hodge.l2 G h (P.asMixed ⊤ p (q + 1) (P.dbar ⊤ p q u)) (P.asMixed ⊤ p (q + 1) w) =
      Hodge.l2 G h (P.asMixed ⊤ p q u) (P.asMixed ⊤ p q (Hodge.dagger G h p q w)) := by
  exact l2_dbar_of_coordinates 𝐞 G h u w

end Adjoint

/-- **The adjoint identity** `⟨∂̄φ, ψ⟩ = ⟨φ, ∂̄*ψ⟩` for scalar forms on a compact Hausdorff complex
manifold. -/
theorem l2Inner_delBar (φ : typedForms E M p q) (ψ : typedForms E M p (q + 1)) :
    g.l2Inner (typedDelBar E M p q φ) ψ = g.l2Inner φ (g.delBarAdjoint ψ) := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h : (formEquiv 𝐞 p q).symm (g.delBarAdjoint ψ) = Hodge.dagger g.toFundamental
      (constantMetric E M) p q ((formEquiv 𝐞 p (q + 1)).symm ψ) :=
    (formEquiv 𝐞 p q).symm_apply_apply _
  rw [l2Inner, l2Inner, formEquiv_symm_typedDelBar, h]
  exact l2_dbar _ _ _ _

/-- The harmonic forms of type `(p, q)`: the kernel of `∂̄∂̄* + ∂̄*∂̄`, where the first
term is absent for `q = 0`. -/
def harmonicForms (p q : ℕ) : Submodule ℂ (typedForms E M p q) :=
  (Hodge.harmonic g.toFundamental (constantMetric E M) p q).map
    (formEquiv 𝐞 p q).toLinearMap

variable (E M p) in
/-- The image of `∂̄` in type `(p, q)`. It is zero for `q = 0`. -/
def delBarRange : (q : ℕ) → Submodule ℂ (typedForms E M p q)
  | 0 => ⊥
  | q + 1 => (typedDelBar E M p q).range

/-- The image of `∂̄*` in type `(p, q)`. -/
abbrev delBarAdjointRange (p q : ℕ) : Submodule ℂ (typedForms E M p q) :=
  (g.delBarAdjoint (p := p) (q := q)).range

omit [CompactSpace M] [T2Space M] in
theorem map_exactForms (q : ℕ) : (Hodge.exactForms (trivialData E M 𝐞) p q).map
    (formEquiv 𝐞 p q).toLinearMap = delBarRange E M p q := by
  cases q with
  | zero => rw [Hodge.exact_zero, Submodule.map_bot]; rfl
  | succ q =>
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨formEquiv 𝐞 p q v, (LinearEquiv.symm_apply_eq _).mp ?_⟩
      rw [formEquiv_symm_typedDelBar, LinearEquiv.symm_apply_apply]
      rfl
    · rintro _ ⟨φ, rfl⟩
      refine ⟨_, ⟨(formEquiv 𝐞 p q).symm φ, rfl⟩, ((LinearEquiv.symm_apply_eq _).mp ?_).symm⟩
      exact formEquiv_symm_typedDelBar φ

theorem map_coexactForms (q : ℕ) :
    (Hodge.coexactForms g.toFundamental (constantMetric E M) p q).map
      (formEquiv 𝐞 p q).toLinearMap = g.delBarAdjointRange p q := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨formEquiv 𝐞 p (q + 1) w, congrArg (fun w ↦ formEquiv 𝐞 p q (Hodge.dagger _ _ p q w))
      ((formEquiv 𝐞 p (q + 1)).symm_apply_apply w)⟩
  · rintro _ ⟨ψ, rfl⟩
    exact ⟨_, ⟨(formEquiv 𝐞 p (q + 1)).symm ψ, rfl⟩, rfl⟩

/-- Two spaces of forms are orthogonal for the `L²` inner product. -/
def IsOrtho (U V : Submodule ℂ (typedForms E M p q)) : Prop :=
  ∀ φ ∈ U, ∀ ψ ∈ V, g.l2Inner φ ψ = 0

/-- **The orthogonal decomposition.** On a compact Hermitian manifold the forms of type `(p, q)` are
the orthogonal direct sum of the harmonic forms, the image of `∂̄` and the image of `∂̄*`: the first
is a complement of the sum of the other two, which are disjoint. The space
of harmonic forms is finite-dimensional. -/
theorem delBar_decomposition (p q : ℕ) :
    FiniteDimensional ℂ (g.harmonicForms p q) ∧
      IsCompl (g.harmonicForms p q) (delBarRange E M p q ⊔ g.delBarAdjointRange p q) ∧
      Disjoint (delBarRange E M p q) (g.delBarAdjointRange p q) ∧
      g.IsOrtho (g.harmonicForms p q) (delBarRange E M p q) ∧
      g.IsOrtho (g.harmonicForms p q) (g.delBarAdjointRange p q) ∧
      g.IsOrtho (delBarRange E M p q) (g.delBarAdjointRange p q) := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  let G := g.toFundamental
  let h := constantMetric E M
  let F := formEquiv (M := M) 𝐞 p q
  obtain ⟨hf, hc, hd, h₁, h₂, h₃, -⟩ := Hodge.theorem_2_120 G h p q
  have ho {U V : Submodule ℂ ((trivialData E M 𝐞).Form ⊤ p q)}
      (hUV : Hodge.Orthogonal G h p q U V) :
      g.IsOrtho (U.map F.toLinearMap) (V.map F.toLinearMap) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hs (w) : (formEquiv (M := M) 𝐞 p q).symm (F.toLinearMap w) = w := F.symm_apply_apply w
    rw [l2Inner, hs, hs]
    exact hUV u hu v hv
  rw [← map_exactForms q, ← g.map_coexactForms q, ← Submodule.map_sup]
  exact ⟨Module.Finite.map (Hodge.harmonic G h p q) F.toLinearMap,
    (Submodule.orderIsoMapComap F).isCompl hc, (Submodule.disjoint_map F.injective hd),
    ho h₁, ho h₂, ho h₃⟩

end ComplexGeometry.HermitianMetric
