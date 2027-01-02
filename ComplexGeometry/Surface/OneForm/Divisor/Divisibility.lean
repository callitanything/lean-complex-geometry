module

public import ComplexGeometry.Surface.OneForm.Wedge
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Section.ScalarSection
import ComplexGeometry.Divisor.Equation.LocalDivisibility
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Manifold.OneForm.Holomorphic.Coordinates

/-!
# Divisors of a holomorphic one-form and of its exterior products
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type} {D : LineCocycle E X ι} {s : D.sections}
  {α β : holomorphicOneForms E X}

/-- In each preferred chart the local equation divides every scalar
coefficient of the one-form. This does not require a smooth support. -/
def DividesForm (s : D.sections) (α : holomorphicOneForms E X) : Prop :=
  ∀ x : X, ∀ v : E, ∃ g : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧
    ∀ᶠ y in 𝓝 x, D.coeff s.val (D.indexAt x) y * g y = chartCovector α.val x y v

omit [FiniteDimensional ℂ E] in
theorem DividesForm.zero (h : DividesForm s α) (x : X) (hx : s.val x = 0) :
    α.val x = 0 := by
  ext v
  change α.val x v = 0
  obtain ⟨g,_,he⟩ := h x v
  simpa only [coeff_indexAt, hx, zero_mul, chartCovector_self] using he.self_of_nhds.symm

omit [FiniteDimensional ℂ E] in
theorem dividesForm_one (α : holomorphicOneForms E X) :
    DividesForm (scalarSection (1 : HolomorphicFunction E X)) α := by
  intro x v
  refine ⟨_,contMDiffAt_apply α (mem_chart_source E x) v,?_⟩
  filter_upwards with y
  change 1 * 1 * _ = _
  rw [one_mul,one_mul]

theorem DividesForm.divides_wedge (h : DividesForm s α)
    (hs : Dense {x | s.val x ≠ 0}) (b : Basis (Fin 2) ℂ E) (β : holomorphicOneForms E X) :
    DividesSection (K := (canonicalLine E X).power 1) s (wedge b α β) := by
  apply dividesSection_of_local hs
  intro x
  obtain ⟨g,hg,eg⟩ := h x (b 0)
  obtain ⟨f,hf,ef⟩ := h x (b 1)
  have hb := contMDiffAt_apply β (mem_chart_source E x)
  refine ⟨_,eventually_contMDiffAt_scalar
    ((hg.mul (hb (b 1))).sub (hf.mul (hb (b 0)))),?_⟩
  filter_upwards [eg,ef] with y hy hz
  change powerCoeff E 1 (fun z ↦ planeWedge b (α.val z).toLinearMap
    (β.val z).toLinearMap) x y = _
  rw [powerCoeff_wedge]
  change chartCovector α.val x y (b 0) * chartCovector β.val x y (b 1) -
    chartCovector α.val x y (b 1) * chartCovector β.val x y (b 0) = _
  rw [← hy,← hz]
  simp only [Pi.mul_apply]
  ring

end ComplexGeometry.holomorphicOneForms
