module

public import ComplexGeometry.LineBundle.Section.Differential.Jet
public import ComplexGeometry.Curve.Divisor.DivisorDegree
public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.Curve.Divisor.ZeroDivisorComparison

/-!
# Jets along a divisor on a complex curve

Each point of multiplicity `m` indexes `m` derivatives, starting with
the value. For an effective divisor, the kernel consists exactly of
maps from its associated line applied to the canonical section.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace CurveDivisor

variable {B : Type*} [TopologicalSpace B] (D : Function.locallyFinsupp B ℤ)

/-- Orders to interpolate at the support of a divisor. -/
def JetIndex := Σ b : Function.support D, Fin (D b.val).toNat

instance finiteJetIndex [CompactSpace B] : Finite (JetIndex D) := by
  let _ : Finite (Function.support D) := D.finite_support.to_subtype
  unfold JetIndex
  infer_instance

theorem card_jetIndex [CompactSpace B] (hD : 0 ≤ D) :
    (Nat.card (JetIndex D) : ℤ) = degree D := by
  classical
  let _ : Finite (Function.support D) := D.finite_support.to_subtype
  let _ : Fintype (Function.support D) := Fintype.ofFinite _
  rw [JetIndex, Nat.card_sigma]
  simp only [Nat.card_fin, Nat.cast_sum, Int.toNat_of_nonneg (hD _)]
  rw [degree_eq_sum]
  symm
  exact Finset.sum_subtype D.finite_support.toFinset (by simp) D

end CurveDivisor

namespace LineCocycle

open CurveDivisor
open scoped ENat

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {ι : Type*} (L : LineCocycle ℂ B ι)

/-- Simultaneous derivatives at the points of the divisor. -/
def jetEvaluation (D : Function.locallyFinsupp B ℤ) :
    L.sections →ₗ[ℂ] (JetIndex D → ℂ) :=
  LinearMap.pi fun i : JetIndex D => L.jetDerivative i.1.val i.2.val

theorem mem_ker_jetEvaluation (D : Function.locallyFinsupp B ℤ) (s : L.sections) :
    s ∈ LinearMap.ker (L.jetEvaluation D) ↔
      ∀ b, ((D b).toNat : ℕ∞) ≤ L.vanishingOrder s b := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hj b
    apply (L.le_vanishingOrder_iff_jetDerivative s b _).mpr
    intro i hi
    by_cases hb : D b = 0
    · simp [hb] at hi
    · have he := congrFun hj (⟨⟨b, hb⟩, ⟨i, hi⟩⟩ : JetIndex D)
      exact he
  · intro ho
    funext i
    exact (L.le_vanishingOrder_iff_jetDerivative s i.1.val _).mp (ho i.1.val) i.2.val i.2.isLt

theorem ker_jetEvaluation [T1Space B] (D : Function.locallyFinsupp B ℤ) (hD : 0 ≤ D) :
    LinearMap.ker (L.jetEvaluation D) =
      LinearMap.range (applyToSection (canonicalSection D hD) L) := by
  have hdense : Dense {x | (canonicalSection D hD).val x ≠ 0} := by
    intro b
    apply mem_closure_iff_frequently.mpr
    by_contra hn
    have hz : ∀ᶠ x in 𝓝 b, (canonicalSection D hD).val x = 0 := by
      simpa using Filter.not_frequently.mp hn
    have ht := ((line D).vanishingOrder_eq_top (canonicalSection D hD)).mpr hz
    rw [vanishingOrder_canonicalSection] at ht
    exact ENat.natCast_ne_top _ ht
  ext s
  rw [L.mem_ker_jetEvaluation D s]
  change (∀ b, ((D b).toNat : ℕ∞) ≤ L.vanishingOrder s b) ↔
    ∃ a : (line D).Hom L, a.mapSections (canonicalSection D hD) = s
  simpa only [vanishingOrder_canonicalSection, DividesSection] using
    (dividesSection_iff_vanishingOrder_le hdense (t := s)).symm

end LineCocycle

end ComplexGeometry
