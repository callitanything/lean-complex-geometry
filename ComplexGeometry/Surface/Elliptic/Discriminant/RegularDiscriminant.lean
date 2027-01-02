module

public import ComplexGeometry.Surface.Elliptic.Period.PeriodData
import ComplexGeometry.Analysis.Lattice.Weierstrass.LatticeDiscriminant
public import ComplexGeometry.Fibration.Period.Discriminant.Polynomial

/-!
# Nonvanishing of the extended discriminant on every regular fiber
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open LineCocycle CategoryTheory

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)

/-- The section in the twelfth power of the dual first direct image. -/
def discriminant : (D.R.power (-12)).sections := D.R.periodDiscriminantSection D.s₄ D.s₆

variable {i b : B}

theorem lattice (hb : b ∈ verticalFlowDomain f.holomorphic D.R D.e i) :
    ∃ _ : DiscreteTopology (timePeriods p (D.flow i) b),
      IsZLattice ℝ (timePeriods p (D.flow i) b) :=
  vertical_flow_lattice f.holomorphic f.surjective D.R D.U D.correction D.e
    (D.entire i) hb (f.connected b).isPreconnected

theorem coeff_discriminant (hb : b ∈ verticalFlowDomain f.holomorphic D.R D.e i) :
    (D.R.power (-12)).coeff D.discriminant.val i b =
      periodDiscriminant (latticeSum (timePeriods p (D.flow i) b) 4)
        (latticeSum (timePeriods p (D.flow i) b) 6) := by
  rw [discriminant,D.R.coeff_periodDiscriminantSection,(D.sums i b hb).1,(D.sums i b hb).2]

theorem discriminant_ne_zero_of_regular
    (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    D.discriminant.val b ≠ 0 := by
  have hi : b ∈ verticalFlowDomain f.holomorphic D.R D.e (D.R.indexAt b) :=
    ⟨D.R.mem_domain b,(mem_regularValueOpen D.e f.holomorphic f.proper b).mpr hb⟩
  obtain ⟨hd,hl⟩ := D.lattice hi
  have he := D.coeff_discriminant hi
  rw [show (D.R.power (-12)).coeff D.discriminant.val (D.R.indexAt b) b =
    D.discriminant.val b from (D.R.power (-12)).coeff_indexAt _ _] at he
  rw [he]
  exact periodDiscriminant_ne_zero _

theorem discriminant_ne_zero : D.discriminant ≠ 0 := by
  obtain ⟨_,b,hb,_⟩ := f.exists_regularFiber
  intro h
  exact D.discriminant_ne_zero_of_regular hb (congrFun (congrArg Subtype.val h) b)

end ComplexGeometry.IsEllipticFibration.PeriodData
