module

public import SeveralComplexVariables.AnalyticGerm.RelativePrimality
import Mathlib.Analysis.Analytic.Constructions

/-!
# Unit changes and finite products of analytic representatives

The representatives need only be analytic near the point of interest.
-/

public section

open Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
  {f g : E → ℂ}

theorem associated_germ_iff (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    Associated (ofAnalyticAt f hf) (ofAnalyticAt g hg) ↔
      ∃ u : E → ℂ, AnalyticAt ℂ u x ∧ u x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, g y = u y * f y := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, hua, hu⟩ := exists_rep (v : AnalyticGerm ℂ x)
    have hun : u x ≠ 0 := by
      apply (AnalyticGerm.isUnit_iff (ofAnalyticAt u hua)).mp
      rw [hu]
      exact v.isUnit
    refine ⟨u, hua, hun, ?_⟩
    apply (ofAnalyticAt_eq_iff (hf := hg) (hg := hua.mul hf)).mp
    calc
      ofAnalyticAt g hg = ofAnalyticAt f hf * (v : AnalyticGerm ℂ x) := hv.symm
      _ = ofAnalyticAt u hua * ofAnalyticAt f hf := by rw [hu, mul_comm]
      _ = ofAnalyticAt (u * f) (hua.mul hf) := (ofAnalyticAt_mul u f hua hf).symm
  · rintro ⟨u, hua, hun, he⟩
    have hu : IsUnit (ofAnalyticAt u hua) :=
      (AnalyticGerm.isUnit_iff _).mpr (by simpa using hun)
    refine ⟨hu.unit, ?_⟩
    rw [hu.unit_spec, ← ofAnalyticAt_mul]
    apply (ofAnalyticAt_eq_iff (hf := hf.mul hua) (hg := hg)).mpr
    filter_upwards [he] with y hy
    simpa [mul_comm] using hy.symm

theorem eventually_associated_germ (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : Associated (ofAnalyticAt f hf) (ofAnalyticAt g hg)) :
    ∀ᶠ y in 𝓝 x, ∀ (hf' : AnalyticAt ℂ f y) (hg' : AnalyticAt ℂ g y),
      Associated (ofAnalyticAt f hf') (ofAnalyticAt g hg') := by
  obtain ⟨u, hua, hun, he⟩ := (associated_germ_iff hf hg).mp h
  filter_upwards [hua.eventually_analyticAt, hua.continuousAt.eventually_ne hun,
    he.eventually_nhds] with y huy hne hey hfy hgy
  exact (associated_germ_iff hfy hgy).mpr ⟨u, huy, hne, hey⟩

variable [Fintype J] {s : J → E → ℂ}

theorem prod_pow_germ (ha : ∀ i, AnalyticAt ℂ (s i) x) (m : J → ℕ)
    (hp : AnalyticAt ℂ (fun y ↦ ∏ i, (s i y) ^ m i) x) :
    ofAnalyticAt _ hp = ∏ i, (ofAnalyticAt (s i) (ha i)) ^ m i := by
  classical
  apply Subtype.ext
  change ((fun y ↦ ∏ i, (s i y) ^ m i : E → ℂ) : Filter.Germ (𝓝 x) ℂ) = _
  have heq : (fun y ↦ ∏ i, (s i y) ^ m i) = ∏ i, (s i) ^ m i := by
    funext y
    simp
  rw [heq]
  change (Filter.Germ.coeRingHom (𝓝 x)) (∏ i, (s i) ^ m i) = _
  rw [map_prod]
  simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, map_pow]
  rfl

theorem analyticAt_prod_pow (ha : ∀ i, AnalyticAt ℂ (s i) x) (m : J → ℕ) :
    AnalyticAt ℂ (fun y ↦ ∏ i, (s i y) ^ m i) x := by
  exact Finset.analyticAt_fun_prod Finset.univ (fun i _ ↦ (ha i).pow (m i))

theorem eventually_associated_prod_pow (hf : AnalyticAt ℂ f x)
    (ha : ∀ i, AnalyticAt ℂ (s i) x) {m : J → ℕ}
    (h : Associated (∏ i, (ofAnalyticAt (s i) (ha i)) ^ m i) (ofAnalyticAt f hf)) :
    ∀ᶠ y in 𝓝 x, ∀ (hf' : AnalyticAt ℂ f y) (ha' : ∀ i, AnalyticAt ℂ (s i) y),
      Associated (∏ i, (ofAnalyticAt (s i) (ha' i)) ^ m i) (ofAnalyticAt f hf') := by
  let P : E → ℂ := fun y ↦ ∏ i, (s i y) ^ m i
  have hp : AnalyticAt ℂ P x := analyticAt_prod_pow ha m
  have hP : Associated (ofAnalyticAt P hp) (ofAnalyticAt f hf) := by
    rw [prod_pow_germ ha m hp]
    exact h
  filter_upwards [eventually_associated_germ hp hf hP] with y hy hfy hay
  have hpy : AnalyticAt ℂ P y := analyticAt_prod_pow hay m
  have hresult := hy hpy hfy
  rwa [prod_pow_germ hay m hpy] at hresult

end ComplexGeometry
