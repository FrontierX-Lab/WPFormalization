import Papers.WP.Proof.Local.RootClosed.Cyclic
import Papers.WP.Proof.Local.TreeElliptic

/-! A single ordinary tree-classification consequence. Source/locator caveats
are explicit in SOURCES.md. There is no surface, carrier, tuple or bound here. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.RootClosed.ClassicalTree
universe u v
variable {V : Type u} {G : Type v} [Group G]

/-- A positive power fixing a vertex makes the original tree isometry
elliptic. No inversions ensures the elliptic fixed point is a VERTEX.
Derived from the characteristic-subtree elliptic/hyperbolic classification
used in Culler–Vogtmann (1996) Section1, printed678, and the nonzero
translation of positive powers on a hyperbolic axis. It is not claimed as
a verbatim numbered result in that paper. Direct Serre retrieval failed. -/
theorem exists_fixed_vertex_of_power_fixed (T : SimpleGraph V) (hT : T.IsTree)
    (rho : G →* Equiv.Perm V)
    (hadj : ∀ a x y, T.Adj (rho a x) (rho a y) ↔ T.Adj x y)
    (hinv : WP.V5.Local.TreeActions.WithoutInversions T rho)
    (a : G) (m : ℕ) (hm : 0 < m) (x : V) (hp : rho (a^m) x = x) :
    ∃ y : V, rho a y = y := by
  classical
  let e : T ≃g T := ⟨rho a,fun {y z} => hadj a y z⟩
  let w (n : ℕ) := rho (a^n) x
  have w0 : w 0 = x := by simp [w]
  have wM : w m = x := hp
  have hShift (n : ℕ) : e (w n) = w (n+1) := by
    change rho a (rho (a^n) x) = rho (a^(n+1)) x
    rw [pow_succ', map_mul]
    rfl
  let S := (Finset.range m).image w
  have hS : S.Nonempty := ⟨w 0,Finset.mem_image_of_mem w (Finset.mem_range.mpr hm)⟩
  have hMaps : S.image e ⊆ S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hy
    have hNm := Finset.mem_range.mp hn
    rw [hShift]
    by_cases h : n+1 < m
    · exact Finset.mem_image_of_mem w (Finset.mem_range.mpr h)
    · rw [show n+1=m by omega,wM,←w0]
      exact Finset.mem_image_of_mem w (Finset.mem_range.mpr hm)
  have hEq : S.image e = S := Finset.eq_of_subset_of_card_le hMaps
    (Finset.card_image_of_injective _ e.injective).ge
  exact WP.V5.Local.TreeActions.fixed_vertex_of_invariant_finite_set T hT e
    (fun y z hz => hinv a y z hz) S hS hEq

end WP.V5.Local.RootClosed.ClassicalTree
