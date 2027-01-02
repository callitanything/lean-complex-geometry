module

public import ComplexGeometry.Divisor.Residual.DivisorVanishing
public import ComplexGeometry.Divisor.LineBundle.DivisorFrames
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction

/-!
# Local coefficients after division by a subdivisor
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
variable {u : moduleCohomology A 0}

variable {i : κ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem ofFun_coeff_change (a : K.sections) (hi : x ∈ K.domain i)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (K.coeff a.val i) x) :
    ∃ c : holomorphicGerms E x, value c = K.factor (K.indexAt x) i x ∧
      ofFun hf = sectionGerm a x * c := by
  have h := (K.regular (K.indexAt x) i x ⟨K.mem_domain x,hi⟩).contMDiffAt
    (((K.domain _).isOpen.inter (K.domain _).isOpen).mem_nhds ⟨K.mem_domain x,hi⟩)
  refine ⟨ofFun h,rfl,?_⟩
  rw [mul_comm]
  apply (ofFun_eq_iff hf (h.mul (K.mem_sections_iff_at_index.mp a.property x))).mpr
  filter_upwards [(K.domain _).isOpen.mem_nhds (K.mem_domain x),
    (K.domain _).isOpen.mem_nhds hi] with y hy hy'
  exact K.coeff_change a.val hy hy'

namespace VanishesOn

variable (h : VanishesOn u a)

/-- A choice of local divisions, before reduction modulo the residual equation. -/
def division (x : M) : moduleStalk A x := (h x).choose

theorem smul_division (x : M) :
    sectionGerm a x • h.division x = cohomologyZeroGerm A x u := (h x).choose_spec.symm

include h in
theorem exists_residual_coeff (F : DivisorFrames s A) (x : M) :
    ∃ g : M → ℂ, ∀ᶠ y in 𝓝 x,
      ∃ (hy : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g y) (c : holomorphicGerms E y),
        value c = K.factor (K.indexAt y) (K.indexAt x) y ∧
        cohomologyZeroGerm A y u = sectionGerm a y • ((c * ofFun hy) • F.frame x y) := by
  have ha := K.mem_sections_iff_at_index.mp a.property x
  obtain ⟨d,hd⟩ := (F.generator x x).generates (h.division x)
  obtain ⟨g,hg,rfl⟩ := exists_rep d
  have he : cohomologyZeroGerm A x u = ofFun (ha.mul hg) • F.frame x x := by
    rw [← h.smul_division x,hd,← mul_smul]
    rfl
  have hh := (isStalkSectionAt_cohomologyZeroGerm u x).eventually_smul (F.regular x)
    (ha.mul hg) he
  refine ⟨g,?_⟩
  filter_upwards [hh,eventually_contMDiffAt_scalar ha,eventually_contMDiffAt_scalar hg,
    (K.domain _).isOpen.mem_nhds (K.mem_domain x)] with y hy hay hgy hi
  obtain ⟨hy,he⟩ := hy
  obtain ⟨c,hc,hc'⟩ := ofFun_coeff_change a hi hay
  refine ⟨hgy,c,hc,?_⟩
  rw [he,show ofFun hy = ofFun hay * ofFun hgy from rfl,hc',mul_assoc,mul_smul]

end VanishesOn

end LineCocycle

end ComplexGeometry
