module

import ComplexGeometry.Surface.Elliptic.LocalProduct.OrbitProductNeighborhood
import ComplexGeometry.Surface.Elliptic.LocalProduct.PeriodHomothety
public import ComplexGeometry.Surface.Elliptic.Period.PeriodData
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# One typical torus over all regular values in the equality case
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
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] {q : B → C}
  (hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hi : Injective q)
  (hχ : structureEulerChar E X = 0)

include D hq hi hχ

theorem exists_regularProductChart {i c : B} (hi' : c ∈ verticalFlowDomain f.holomorphic D.R D.e i)
    [DiscreteTopology (timePeriods p (D.flow i) c)] (b : B)
    (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    let L := timePeriods p (D.flow i) c
    ∃ Z : Set C, IsOpen Z ∧ q b ∈ Z ∧
      Z ⊆ q '' (regularValueOpen D.e f.holomorphic f.proper : Set B) ∧
      ∃ e : PartialDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) X
        (C × AddAction.orbitRel.Quotient L ℂ) ∞,
        e.source = (q ∘ p) ⁻¹' Z ∧ e.target = Z ×ˢ univ ∧ ∀ x ∈ e.source, (e x).1 = q (p x) := by
  let j := D.R.indexAt b
  have hj : b ∈ D.R.domain j := D.R.mem_domain b
  have hb' : b ∈ verticalFlowDomain f.holomorphic D.R D.e j :=
    ⟨hj,(mem_regularValueOpen _ _ _ _).mpr hb⟩
  obtain ⟨a,ha⟩ := D.exists_period_scale hχ hi' hj
  obtain ⟨Z,hZ,hbZ,hsub,hchart⟩ := (D.entire j).exists_productChart D.e f.holomorphic
    (verticalFlowDomain _ _ _ _).isOpen
    (fun x hx ↦ (mem_regularValueOpen D.e _ _ _).mp hx.2 x rfl)
    (fun x hx ↦ verticalField_ne_zero_of_regular f.holomorphic f.surjective D.R D.U
      D.correction D.e hx.1 ((mem_regularValueOpen D.e _ _ _).mp hx.2))
    (fun d _ ↦ (f.connected d).isPreconnected) hq hi (timePeriods p (D.flow i) c)
    (a := a) hb' (f.connected b).nonempty (ha.mono fun _ h ↦ ⟨h.1,h.2.1,h.2.2.2⟩)
  exact ⟨Z,hZ,hbZ,hsub.trans (image_mono (fun _ hx ↦ hx.2)),hchart⟩

end ComplexGeometry.IsEllipticFibration.PeriodData
