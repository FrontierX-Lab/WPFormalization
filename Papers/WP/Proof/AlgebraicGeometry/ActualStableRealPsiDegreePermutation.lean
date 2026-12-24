import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGeometricPsi
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedPermutationGeometry

/-! Transfer finite relabelling of the pure integral to signed lists, including multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

private theorem relabel_ofFn (d e : Fin n → ℤ) (h : (List.ofFn d).Perm (List.ofFn e))
    (H : ∀ (v : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
      actualMixed hr 0 (v ∘ σ) = actualMixed hr 0 v) :
    actualMixed hr 0 (fun i => (d i).toNat) = actualMixed hr 0 (fun i => (e i).toNat) := by
  obtain ⟨σ, hs⟩ := exists_markingPerm_of_degreePerm d e h
  have ht : (fun i => (e i).toNat) = (fun i => (d i).toNat) ∘ σ :=
    funext fun i => congrArg Int.toNat (hs i).symm
  rw [ht, H]

private theorem relabel_lists (g : ℕ) (d e : List ℤ) (h : d.Perm e)
    (H : ∀ {k : ℕ} (hs : 2 < 2 * g + k) (v : Fin k → ℕ) (σ : Equiv.Perm (Fin k)),
      actualMixed hs 0 (v ∘ σ) = actualMixed hs 0 v)
    (h₁ : WP.Stable g d.length) (h₂ : WP.Stable g e.length) :
    actualMixed h₁ 0 (fun i => (d.get i).toNat) =
    actualMixed h₂ 0 (fun i => (e.get i).toNat) := by
  have aux (k l : ℕ) (a : Fin k → ℤ) (b : Fin l → ℤ) (hk : WP.Stable g k)
      (hl : WP.Stable g l) (hp : (List.ofFn a).Perm (List.ofFn b)) :
      actualMixed hk 0 (fun i => (a i).toNat) = actualMixed hl 0 (fun i => (b i).toNat) := by
    have hkl : k = l := by simpa only [List.length_ofFn] using hp.length_eq
    subst l
    exact relabel_ofFn hk a b hp (H hk)
  exact aux _ _ d.get e.get h₁ h₂ (by simpa only [List.ofFn_get] using h)

theorem geometricPsi_symmetry_of_relabel (g : ℕ)
    (H : ∀ {k : ℕ} (hs : 2 < 2 * g + k) (v : Fin k → ℕ) (σ : Equiv.Perm (Fin k)),
      actualMixed hs 0 (v ∘ σ) = actualMixed hs 0 v)
    (d e : List ℤ) (h : d.Perm e) : geometricPsi g d = geometricPsi g e := by
  by_cases hs : WP.Stable g d.length
  · have ht : WP.Stable g e.length := h.length_eq ▸ hs
    by_cases hd : ∀ a ∈ d, 0 ≤ a
    · rw [geometricPsi_eq g d hs hd, geometricPsi_eq g e ht
        (fun a ha => hd a (h.mem_iff.mpr ha))]
      exact relabel_lists g d e h H hs ht
    · push Not at hd
      obtain ⟨a,ha,hn⟩ := hd
      rw [geometricPsi_vanish g d (.inr (.inl ⟨a,ha,hn⟩)),
        geometricPsi_vanish g e (.inr (.inl ⟨a,h.mem_iff.mp ha,hn⟩))]
  · rw [geometricPsi_vanish g d (.inl hs),
      geometricPsi_vanish g e (.inl (by rwa [← h.length_eq]))]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
