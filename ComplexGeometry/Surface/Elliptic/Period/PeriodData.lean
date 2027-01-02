module

import ComplexGeometry.Surface.Elliptic.Period.VerticalForm
import ComplexGeometry.Surface.Elliptic.Discriminant.VerticalDiscriminant
public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalFlow

/-!
# Period data on a compact elliptic surface
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open LineCocycle CategoryTheory

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B}

/-- A choice of the first direct image, the normalized form, the
corresponding time actions and the two extended lattice sums. The
existence theorem constructs all the entries from relative minimality. -/
structure PeriodData (f : IsEllipticFibration E p) where
  R : LineCocycle ℂ B B
  firstImage : Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage f.holomorphic)
  euler : structureEulerChar E X = -R.degree
  e : E ≃ₗ[ℂ] ℂ × ℂ
  U : ((R.homLine (canonicalLine ℂ B)).pullback f.holomorphic).Hom (canonicalLine E X)
  correction : IsPrimitiveCorrection f.holomorphic f.surjective U
  flow : B → ℂ → X → X
  entire : ∀ i, IsEntireFiberFlow p (verticalField f.holomorphic f.surjective R U correction e i)
    (verticalFlowDomain f.holomorphic R e i) (flow i)
  s₄ : (R.power (-4)).sections
  s₆ : (R.power (-6)).sections
  sums : ∀ i, ∀ b ∈ verticalFlowDomain f.holomorphic R e i,
    (R.power (-4)).coeff s₄.val i b = latticeSum (timePeriods p (flow i) b) 4 ∧
    (R.power (-6)).coeff s₆.val i b = latticeSum (timePeriods p (flow i) b) 6

theorem nonempty_periodData (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p) :
    Nonempty f.PeriodData := by
  obtain ⟨R,U,hR,hχ,hU⟩ := f.exists_vertical_form hm
  obtain ⟨e,_⟩ := f.regular_genus
  choose F hF using exists_vertical_flow f.holomorphic f.surjective R U hU e
  obtain ⟨s,t,hst⟩ := exists_vertical_discriminant f.holomorphic f.surjective R U hU e hF
    f.connected
  exact ⟨⟨R,hR,hχ,e,U,hU,F,hF,s,t,fun i b hb ↦
    ⟨(hst i b hb).1,(hst i b hb).2.1⟩⟩⟩

end ComplexGeometry.IsEllipticFibration
