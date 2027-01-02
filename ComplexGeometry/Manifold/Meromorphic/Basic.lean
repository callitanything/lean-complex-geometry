module

public import ComplexGeometry.Manifold.Meromorphic.Germs
public import ComplexGeometry.Manifold.Germ.GermCoordinates
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# The algebra of locally representable meromorphic functions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x a : M} {f g : M → ℂ}

namespace MeromorphicFunction

open holomorphicGerms

variable {u v : ∀ y : M, meromorphicGerms E y}
variable {p q : M → ℂ}

theorem RepresentsAt.add (h : RepresentsAt E u f g x) (k : RepresentsAt E v p q x) :
    RepresentsAt E (u + v) (f * q + g * p) (g * q) x := by
  obtain ⟨hf, hg, hn, he⟩ := h
  obtain ⟨hp, hq, hm, hv⟩ := k
  refine ⟨(hf.mul hq).add (hg.mul hp), hg.mul hq, mul_ne_zero hn hm, ?_⟩
  change u x + v x = toFraction E x (ofFun hf * ofFun hq + ofFun hg * ofFun hp) /
    toFraction E x (ofFun hg * ofFun hq)
  rw [he, hv, div_add_div _ _ (toFraction_eq_zero_iff.not.mpr hn)
    (toFraction_eq_zero_iff.not.mpr hm), map_add, map_mul, map_mul, map_mul]

theorem RepresentsAt.mul (h : RepresentsAt E u f g x) (k : RepresentsAt E v p q x) :
    RepresentsAt E (u * v) (f * p) (g * q) x := by
  obtain ⟨hf, hg, hn, he⟩ := h
  obtain ⟨hp, hq, hm, hv⟩ := k
  refine ⟨hf.mul hp, hg.mul hq, mul_ne_zero hn hm, ?_⟩
  change u x * v x = toFraction E x (ofFun hf * ofFun hp) /
    toFraction E x (ofFun hg * ofFun hq)
  rw [he, hv, div_mul_div_comm, map_mul, map_mul]

theorem RepresentsAt.inv (h : RepresentsAt E u f g x) (hu : u x ≠ 0) :
    RepresentsAt E u⁻¹ g f x := by
  have hn := h.zero_iff.not.mp hu
  obtain ⟨hf, hg, _, he⟩ := h
  refine ⟨hg, hf, (ofFun_eq_zero_iff hf).not.mpr hn, ?_⟩
  rw [Pi.inv_apply, he, inv_div]

end MeromorphicFunction

variable (E M) in
/-- A family of meromorphic germs locally given by a single quotient.
There is no condition on the common zero set of the representatives. -/
def meromorphicFunctions : Subalgebra ℂ (∀ y : M, meromorphicGerms E y) where
  carrier := {u | ∀ x : M, ∃ f g : M → ℂ, ∀ᶠ y in 𝓝 x, MeromorphicFunction.RepresentsAt E u f g y}
  add_mem' := by
    intro u v hu hv x
    obtain ⟨f, g, hf⟩ := hu x
    obtain ⟨p, q, hp⟩ := hv x
    exact ⟨_, _, (hf.and hp).mono fun _ hy ↦ hy.1.add hy.2⟩
  mul_mem' := by
    intro u v hu hv x
    obtain ⟨f, g, hf⟩ := hu x
    obtain ⟨p, q, hp⟩ := hv x
    exact ⟨_, _, (hf.and hp).mono fun _ hy ↦ hy.1.mul hy.2⟩
  algebraMap_mem' c _ := ⟨_, _, Eventually.of_forall (MeromorphicFunction.representsAt_const c)⟩

namespace meromorphicFunctions

open MeromorphicFunction

theorem exists_representatives (u : meromorphicFunctions E M) (x : M) :
    ∃ f g : M → ℂ, ∀ᶠ y in 𝓝 x, RepresentsAt E u.val f g y := u.property x

variable (E x) in
/-- Restriction to a germ, including points of indeterminacy. -/
def germ : meromorphicFunctions E M →ₐ[ℂ] meromorphicGerms E x where
  toFun u := u.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem germ_apply (u : meromorphicFunctions E M) : germ E x u = u.val x := rfl

end meromorphicFunctions

end ComplexGeometry
