import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion

/-! Fixed source disks can contract before the essential motion even when
their images move between the terminal parallels. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology

namespace WP.Spectral.RelativeGeodesic

/-- The inverse image of a point stabilizes once the point leaves the
shrinking supports of the successive endpoint homeomorphisms. -/
theorem inverse_stable_outside_shrinking_homeomorph_motion
    {X : Type*} [TopologicalSpace X] (E step : ℕ → X ≃ₜ X) (R : ℕ → Set X)
    (hStep : ∀ k y, E (k+1) y = step k (E k y))
    (hAnti : Antitone R) (hFix : ∀ k x, x ∉ R k → step k x = x) :
    ∀ n k, n ≤ k → ∀ x ∉ R n, (E k).symm x = (E n).symm x := by
  intro n k hnk
  induction k, hnk using Nat.le_induction with
  | base => simp
  | succ k hnk ih =>
    intro x hx
    have hxk : x ∉ R k := fun hk => hx (hAnti hnk hk)
    have he : E (k+1) ((E k).symm x) = x := by
      rw [hStep,Homeomorph.apply_symm_apply,hFix k x hxk]
    exact ((E (k+1)).symm_apply_eq.mpr he.symm).trans (ih x hx)

/-- When the moving essential family acts after the contractions in the
source disks, its closed supports together with the transported disks
still shrink. The additional stationary remnants are finite, even when
some source centers never leave the essential supports. -/
theorem transported_null_supports_shrink
    {X : Type*} [TopologicalSpace X] (E N : ℕ → X ≃ₜ X) (R D : ℕ → Set X)
    (hRAnti : Antitone R) (hDAnti : Antitone D)
    (hRClosed : ∀ k, IsClosed (R k)) (hDClosed : ∀ k, IsClosed (D k))
    (hCenters : (⋂ k, D k).Finite)
    (hE : ∀ n k, n ≤ k → ∀ x ∉ R n, (E k).symm x = (E n).symm x)
    (hN : ∀ n k, n ≤ k → ∀ x ∉ D n, (N k).symm x = (N n).symm x) :
    let S (k : ℕ) := R k ∪ E k '' D k
    Antitone S ∧ (∀ k, IsClosed (S k)) ∧
      (∃ extra : Set X, extra.Finite ∧ (⋂ k, S k) = (⋂ k, R k) ∪ extra) ∧
      ∀ n k, n ≤ k → ∀ x ∉ S n,
        (N k).symm ((E k).symm x) = (N n).symm ((E n).symm x) := by
  classical
  let S (k : ℕ) := R k ∪ E k '' D k
  change Antitone S ∧ (∀ k, IsClosed (S k)) ∧ _
  have hImage (k : ℕ) (x : X) : x ∈ E k '' D k ↔ (E k).symm x ∈ D k := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [Homeomorph.symm_apply_apply] using hy
    · exact fun h => ⟨(E k).symm x,h,(E k).apply_symm_apply x⟩
  refine ⟨?_,fun k => (hRClosed k).union ((E k).isClosedMap _ (hDClosed k)),?_,?_⟩
  · intro n k hnk x hx
    rcases hx with hx | hx
    · exact Or.inl (hRAnti hnk hx)
    · by_cases hn : x ∈ R n
      · exact Or.inl hn
      · refine Or.inr ((hImage n x).mpr ?_)
        rw [← hE n k hnk x hn]
        exact hDAnti hnk ((hImage k x).mp hx)
  · let extra := (⋂ k, S k) \ (⋂ k, R k)
    let exit (y : X) := if h : ∃ k, E k y ∉ R k then E (Nat.find h) y else y
    have hExtra : extra ⊆ exit '' (⋂ k, D k) := by
      intro x hx
      obtain ⟨n,hn⟩ : ∃ n, x ∉ R n := by simpa only [mem_iInter,not_forall] using hx.2
      let y := (E n).symm x
      have hEq (k : ℕ) (hk : n ≤ k) : (E k).symm x = y := hE n k hk x hn
      have hy (k : ℕ) : y ∈ D k := by
        let l := max n k
        have hl : x ∈ S l := mem_iInter.mp hx.1 l
        have hxl : x ∉ R l := fun h => hn (hRAnti (le_max_left n k) h)
        have hl' : x ∈ E l '' D l := hl.resolve_left hxl
        exact hDAnti (le_max_right n k) (hEq l (le_max_left n k) ▸ (hImage l x).mp hl')
      have he : E n y = x := (E n).apply_symm_apply x
      have hExit : ∃ k, E k y ∉ R k := ⟨n,he ▸ hn⟩
      refine ⟨y,mem_iInter.mpr hy,?_⟩
      dsimp only [exit]
      rw [dite_eq_left hExit]
      have hMin := Nat.find_spec hExit
      have hLe : Nat.find hExit ≤ n := Nat.find_min' hExit (he ▸ hn)
      have hInv := hE (Nat.find hExit) n hLe (E (Nat.find hExit) y) hMin
      rw [Homeomorph.symm_apply_apply] at hInv
      exact ((E n).symm_apply_eq.mp hInv).trans he
    exact ⟨extra,(hCenters.image exit).subset hExtra,by
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ ⋂ k, R k
        · exact Or.inl h
        · exact Or.inr ⟨hx,h⟩
      · rintro (hx | hx)
        · exact mem_iInter.mpr (fun k => Or.inl (mem_iInter.mp hx k))
        · exact hx.1⟩
  · intro n k hnk x hx
    have hn : x ∉ R n := fun h => hx (Or.inl h)
    rw [hE n k hnk x hn]
    exact hN n k hnk _ (fun h => hx (Or.inr ((hImage n x).mpr h)))

end WP.Spectral.RelativeGeodesic
