module

public import ComplexGeometry.Surface.Elliptic.KodairaDimension.DegreeZero
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Effective
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.GenusZero
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Elliptic.KodairaDimension.KodairaCriteria
import ComplexGeometry.Surface.Elliptic.KodairaDimension.Plurigenera
import ComplexGeometry.Topology.Excision.ProperCollapse
public import ComplexGeometry.Surface.Elliptic.RegularFiber
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDivisor
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberDenominator

/-!
# The twelfth canonical power of an elliptic surface over a rational curve
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CategoryTheory CurveDivisor

section ChosenFiber

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)
  (hb : curveGenus B = 0) (hχ : 0 ≤ structureEulerChar E X)

include hc hg hm hb hχ

/-- Part (i) of BHPV V.12.4 over a rational curve,
given nonnegativity of the holomorphic Euler characteristic. -/
private theorem kodairaDimension_eq_zero_iff_twelfth_power_of_elliptic :
    kodairaDimension E X = 0 ↔ ((canonicalLine E X).power 12).IsTrivial := by
  have hs := surjective_of_nonempty_regularFiber hp hp.continuous.isProperMap hd hc.nonempty
  rw [isTrivial_canonicalLine_power_iff,mem_trivialDegrees_iff_order_dvd]
  constructor
  · intro hk
    have hz := ellipticDegree_eq_zero_of_kodairaDimension_zero hp e c hd hc hg hm hs hk
    rw [canonicalOrder_of_elliptic_genus_zero hp e c hd hc hg hm hs hb hz]
    have h : 0 ≤ 2 * (curveGenus B : ℤ) + structureEulerChar E X := by omega
    exact_mod_cast commonDenominator_dvd_twelve_of_ellipticDegree_zero hp hs h hz
  · intro h
    rw [kodairaDimension_eq_zero_iff_elliptic hp e c hd hc hg hm,isTorsion_canonicalLine_iff]
    exact Nat.pos_of_ne_zero fun ho ↦ by simp [ho] at h

/-- Part (ii) uses the rounded degree in degree twelve. This test for
negative Kodaira dimension does not require a torsion calculation. -/
private theorem kodairaDimension_eq_bot_iff_plurigenus_twelve_of_elliptic :
    kodairaDimension E X = ⊥ ↔ plurigenus E X 12 = 0 := by
  have hs := surjective_of_nonempty_regularFiber hp hp.continuous.isProperMap hd hc.nonempty
  have h : 0 ≤ 2 * (curveGenus B : ℤ) + structureEulerChar E X := by omega
  have h₁ : 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X =
      structureEulerChar E X - 2 := by omega
  have ht := roundedDegree_twelve_neg_iff_elliptic hp hs h
  rw [h₁] at ht
  rw [kodairaDimension_of_elliptic_genus_zero hp e c hd hc hg hm hs hb,
    plurigenus_of_elliptic_genus_zero hp e c hd hc hg hm hs hb]
  have hneg (n : ℤ) : (n + 1).toNat = 0 ↔ n < 0 := by omega
  rw [hneg,ht]
  split_ifs with hn ht' <;> simp [hn]

/-- A single degree suffices for the effective divisor test on a
rational base under the same nonnegativity hypothesis. -/
private theorem kodairaDimension_eq_one_iff_twelfth_vanishing_of_elliptic :
    kodairaDimension E X = 1 ↔
      ∃ f ∈ canonicalPower E X 12, f ≠ 0 ∧ ∃ x, f x = 0 := by
  let : ConnectedSpace X := { toNonempty := hc.nonempty.to_type }
  constructor
  · intro h
    have ht : plurigenus E X 12 ≠ 0 := by
      rw [ne_eq,← kodairaDimension_eq_bot_iff_plurigenus_twelve_of_elliptic
        hp e c hd hc hg hm hb hχ,h]
      simp
    obtain ⟨f,hf,hne⟩ := (plurigenus_pos_iff E X 12).mp (Nat.pos_of_ne_zero ht)
    exact ⟨f,hf,hne,exists_zero_of_kodairaDimension_one h (by decide : 0 < (12 : ℕ)) hf⟩
  · rintro ⟨f,hf,hne,x,hx⟩
    exact kodairaDimension_eq_one_of_elliptic_vanishing hp e c hd hc hg hm
      (by decide : 0 < (12 : ℕ)) hf hne hx

end ChosenFiber

namespace IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)
  (hb : curveGenus B = 0)

include f hm hb

/-- For a relatively minimal elliptic fibration on a compact preconnected Hausdorff surface over a
curve of genus zero, Kodaira dimension zero is equivalent to triviality of the twelfth
canonical power. The model, surface, and curve are in `Type` as in the canonical-power comparison. -/
theorem kodairaDimension_eq_zero_iff_twelfth_power :
    kodairaDimension E X = 0 ↔ ((canonicalLine E X).power 12).IsTrivial := by
  let : T2Space B := t2Space_of_proper_surjective f.proper f.surjective
  have hbase : CompactSpace B ∧ ConnectedSpace B ∧ Nontrivial B :=
    IsEllipticFibration.base_properties (E := E) (X := X) (B := B) (p := p) f
  obtain ⟨_,_,_⟩ := hbase
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  exact kodairaDimension_eq_zero_iff_twelfth_power_of_elliptic f.holomorphic e c hd hc hg hm hb
    (f.structureEulerChar_nonneg hm)

/-- For a relatively minimal elliptic fibration on a compact preconnected Hausdorff surface over a
curve of genus zero, Kodaira dimension minus infinity is equivalent to vanishing of the
twelfth plurigenus. The model, surface, and curve are in `Type` as in the canonical-power comparison. -/
theorem kodairaDimension_eq_bot_iff_plurigenus_twelve :
    kodairaDimension E X = ⊥ ↔ plurigenus E X 12 = 0 := by
  let : T2Space B := t2Space_of_proper_surjective f.proper f.surjective
  have hbase : CompactSpace B ∧ ConnectedSpace B ∧ Nontrivial B :=
    IsEllipticFibration.base_properties (E := E) (X := X) (B := B) (p := p) f
  obtain ⟨_,_,_⟩ := hbase
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  exact kodairaDimension_eq_bot_iff_plurigenus_twelve_of_elliptic f.holomorphic e c hd hc hg hm hb
    (f.structureEulerChar_nonneg hm)

/-- For a relatively minimal elliptic fibration on a compact preconnected Hausdorff surface over a
curve of genus zero, Kodaira dimension one is equivalent to a nonzero twelfth canonical
power function having a zero. The model, surface, and curve are in `Type` as in the canonical-power
comparison. -/
theorem kodairaDimension_eq_one_iff_twelfth_vanishing :
    kodairaDimension E X = 1 ↔
      ∃ g ∈ canonicalPower E X 12, g ≠ 0 ∧ ∃ x, g x = 0 := by
  let : T2Space B := t2Space_of_proper_surjective f.proper f.surjective
  have hbase : CompactSpace B ∧ ConnectedSpace B ∧ Nontrivial B :=
    IsEllipticFibration.base_properties (E := E) (X := X) (B := B) (p := p) f
  obtain ⟨_,_,_⟩ := hbase
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  exact kodairaDimension_eq_one_iff_twelfth_vanishing_of_elliptic f.holomorphic e c hd hc hg hm hb
    (f.structureEulerChar_nonneg hm)

end IsEllipticFibration

end ComplexGeometry
