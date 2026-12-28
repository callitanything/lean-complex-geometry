module

public import ComplexGeometry.LineBundle.Section.Power.Root
public import ComplexGeometry.Curve.Germ.VanishingOrder
public import ComplexGeometry.Curve.Map.CurveRamification

/-!
# Multiplicity after pullback of a section

Use the same preferred frame downstairs and in the pulled-back line.
Restriction to an open preserves the order without a factor.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ) ∞ C] {p : B → C} {b : B}

theorem ramificationIndexAt_subtype (U : Opens B) (b : U) :
    ramificationIndexAt (Subtype.val : U → B) b = 1 := by
  classical
  let q : B → U := Function.extend Subtype.val id (fun _ ↦ b)
  have hq (x : U) : q x.val = x := Subtype.val_injective.extend_apply id (fun _ ↦ b) x
  have hqsm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ q b.val := by
    apply contMDiffAt_subtype_iff.mp
    have he : q ∘ (Subtype.val : U → B) = id := funext hq
    change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (q ∘ (Subtype.val : U → B)) b
    rw [he]
    exact contMDiffAt_id
  exact ramificationIndexAt_eq_one_of_leftInverse contMDiff_subtypeVal.contMDiffAt hqsm
    (Filter.Eventually.of_forall hq)

theorem curveOrderAt_subtype {f : B → ℂ} {U : Opens B} (x : U)
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x.val) :
    curveOrderAt (f ∘ (Subtype.val : U → B)) x = curveOrderAt f x.val := by
  simpa [ramificationIndexAt_subtype] using
    curveOrderAt_comp hf (contMDiff_subtypeVal (U := U)).contMDiffAt

namespace LineCocycle

variable {ι : Type*}

theorem vanishingOrder_pullbackSections (L : LineCocycle ℂ C ι)
    (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ p) (s : L.sections) (b : B) :
    (L.pullback hp).vanishingOrder (L.pullbackSections hp s) b =
      L.vanishingOrder s (p b) * ramificationIndexAt p b := by
  have hs := (L.mem_sections_iff_at_index.mp s.property) (p b)
  change curveOrderAt ((L.coeff s.val (L.indexAt (p b))) ∘ p) b = _
  exact curveOrderAt_comp hs hp.contMDiffAt

theorem vanishingOrder_toOpen (L : LineCocycle ℂ B ι) (s : L.sections) (U : Opens B) (x : U) :
    (L.restrict U).vanishingOrder (L.toOpen U s) x = L.vanishingOrder s x.val := by
  have hs := (L.mem_sections_iff_at_index.mp s.property) x.val
  change curveOrderAt ((L.coeff s.val (L.indexAt x.val)) ∘ (Subtype.val : U → B)) x = _
  exact curveOrderAt_subtype x hs

theorem HasSectionRoot.dvd_vanishingOrder {L : LineCocycle ℂ B ι} {s : L.sections}
    {n : ℕ} (h : L.HasSectionRoot s n) (b : B) :
    (n : ℕ∞) ∣ L.vanishingOrder s b := by
  obtain ⟨R, a, e, he⟩ := h
  rw [← he, e.vanishingOrder_eq, R.vanishingOrder_powSection]
  exact dvd_mul_right _ _

end LineCocycle

end ComplexGeometry
