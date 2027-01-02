module

public import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity
public import ComplexGeometry.LineBundle.Stalk.LineStalk
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Divisor.LineBundle.DivisorFrames

/-!
# Cancellation of a local equation and the residual ideal
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}
variable {a : K.sections} {b : K.Hom L}

theorem injective_mul_sectionGerm (ha : Dense {y | a.val y ≠ 0}) (x : M) :
    Injective (sectionGerm a x * ·) := by
  intro u v h
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  obtain ⟨g,hg,rfl⟩ := exists_rep v
  let i := K.indexAt x
  have hc := K.mem_sections_iff_at_index.mp a.property x
  have he := (ofFun_eq_iff (hc.mul hf) (hc.mul hg)).mp h
  apply (ofFun_eq_iff hf hg).mpr
  filter_upwards [eventually_contMDiffAt_scalar hf,eventually_contMDiffAt_scalar hg,
    eventually_eventually_nhds.mpr he,(K.domain i).isOpen.mem_nhds (K.mem_domain x)] with y hfy hgy hey hy
  by_contra hn
  have hd := (hfy.continuousAt.sub hgy.continuousAt).eventually_ne (sub_ne_zero.mpr hn)
  obtain ⟨z,⟨hnz,hez,hzi⟩,hz⟩ := mem_closure_iff_nhds.mp (ha y) _
    (inter_mem hd (inter_mem hey ((K.domain i).isOpen.mem_nhds hy)))
  have hc' : K.coeff a.val i z ≠ 0 := (K.coeff_eq_zero_iff _ hzi).not.mpr hz
  exact hnz (sub_eq_zero.mpr (mul_left_cancel₀ hc' hez))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem dense_nonzero_factors (he : b.mapSections a = s)
    (hd : Dense {y | s.val y ≠ 0}) :
    Dense {y | a.val y ≠ 0} ∧ Dense {y | b.val y ≠ 0} := by
  constructor
  · apply hd.mono
    intro y hy h
    apply hy
    rw [← he,Hom.mapSections_apply,h,mul_zero]
  · apply hd.mono
    intro y hy h
    apply hy
    rw [← he,Hom.mapSections_apply,h,zero_mul]

theorem dvd_sectionGerm_mul_iff (he : b.mapSections a = s)
    (hd : Dense {y | s.val y ≠ 0}) (u : holomorphicGerms E x) :
    sectionGerm s x ∣ sectionGerm a x * u ↔ sectionGerm b x ∣ u := by
  rw [← he,sectionGerm_mapSections]
  constructor
  · rintro ⟨v,hv⟩
    rw [mul_assoc] at hv
    exact ⟨v,injective_mul_sectionGerm (dense_nonzero_factors he hd).1 x hv⟩
  · exact mul_dvd_mul_left _

end LineCocycle

end ComplexGeometry
