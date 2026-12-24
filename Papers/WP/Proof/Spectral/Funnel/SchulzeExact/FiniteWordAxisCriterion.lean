import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.BlockLetterRepresentation
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CyclicWordSectors
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SectorEndpointAxis

/-! The signed-sector compact-axis criterion for cyclic source codes with
a sign change or a repeated end letter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Spectral.FunnelPingPongProof
open FreeGroup

def CompactOrbitSectorRadius (R : ℝ) : Prop :=
  ∀ (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
      (aSide aSign bSign : Bool) (k l : ℝ), 1 ≤ k → 1 ≤ l →
      (∀ n : ℕ, k ≤ letterSign aSign * signedCoordinate true
        ((if aSide then g else g⁻¹) ^ (n + 1) • UpperHalfPlane.I)) →
      (∀ n : ℕ, l ≤ letterSign (!bSign) * signedCoordinate false
        ((if !aSide then g else g⁻¹) ^ (n + 1) • UpperHalfPlane.I)) →
      (aSign ≠ bSign ∨ 3 ≤ k ∨ 3 ≤ l) →
      (range (hyperbolicAxis g hg) ∩ closedBall UpperHalfPlane.I R).Nonempty

theorem exists_compactOrbitSectorRadius : ∃ R ≥ 0, CompactOrbitSectorRadius R :=
  exists_ball_meeting_axes_of_signed_sectors

/-- Set membership is in the actual original invariant hyperbolic geodesic. -/
def HasCompactAxis (g : SL(2, ℝ)) (R : ℝ) : Prop :=
  ∃ hg : 2 < |Matrix.trace g.val|,
    (range (hyperbolicAxis g hg) ∩ closedBall UpperHalfPlane.I R).Nonempty

private theorem axis_of_sectors {R : ℝ} (hR : CompactOrbitSectorRadius R)
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|) (p q : Letter) (k l : ℝ)
    (hGen : p.1 ≠ q.1) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hp : ∀ n : ℕ, k ≤ letterSign p.2 * signedCoordinate p.1 (g ^ (n + 1) • UpperHalfPlane.I))
    (hq : ∀ n : ℕ, l ≤ letterSign (!q.2) * signedCoordinate q.1 (g⁻¹ ^ (n + 1) • UpperHalfPlane.I))
    (hGood : p.2 ≠ q.2 ∨ 3 ≤ k ∨ 3 ≤ l) :
    HasCompactAxis g R := by
  refine ⟨hg, ?_⟩
  rcases p with ⟨a,s⟩
  rcases q with ⟨b,t⟩
  cases a <;> cases b <;> simp at hGen
  · refine hR g hg false (!t) (!s) l k hl hk hq (by simpa using hp) ?_
    rcases hGood with hSign | hK | hL
    · exact Or.inl (fun he => hSign (by simpa using congrArg Bool.not he.symm))
    · exact Or.inr (Or.inr hK)
    · exact Or.inr (Or.inl hL)
  · exact hR g hg true s t k l hk hl hp hq hGood

theorem axis_of_cyclicWord_end_shapes {R : ℝ} (hR : CompactOrbitSectorRadius R)
    (w : ℝ) (hw : 2 ≤ w) (L : List Letter) (hL : IsCyclicallyReduced L)
    (hHyper : 2 < |Matrix.trace (sourceHom w (mk L)).val|)
    (p q : Letter) (hGen : p.1 ≠ q.1)
    (hFirst : ∃ ls, L = p :: ls) (hLast : ∃ ls, L = ls ++ [q])
    (hGood : p.2 ≠ q.2 ∨ (∃ ls, L = p :: p :: ls) ∨ (∃ ls, L = ls ++ [q,q])) :
    HasCompactAxis (sourceHom w (mk L)) R := by
  have hp : ∀ n : ℕ, 1 ≤ letterSign p.2 * signedCoordinate p.1
      ((sourceHom w (mk L)) ^ (n + 1) • UpperHalfPlane.I) := by
    obtain ⟨ls,he⟩ := hFirst
    subst L
    exact cyclicSourceOrbit_sector w hw p ls hL
  have hq : ∀ n : ℕ, 1 ≤ letterSign (!q.2) * signedCoordinate q.1
      ((sourceHom w (mk L))⁻¹ ^ (n + 1) • UpperHalfPlane.I) := by
    obtain ⟨ls,he⟩ := hLast
    subst L
    exact cyclicSourceOrbit_inverse_sector w hw q ls hL
  rcases hGood with hs | ⟨ls,he⟩ | ⟨ls,he⟩
  · exact axis_of_sectors hR _ hHyper p q 1 1 hGen le_rfl le_rfl hp hq (Or.inl hs)
  · subst L
    exact axis_of_sectors hR _ hHyper p q 3 1 hGen (by norm_num) le_rfl
      (cyclicSourceOrbit_deep_sector w hw p ls hL) hq (Or.inr (Or.inl le_rfl))
  · subst L
    exact axis_of_sectors hR _ hHyper p q 1 3 hGen le_rfl (by norm_num)
      hp (cyclicSourceOrbit_inverse_deep_sector w hw q ls hL) (Or.inr (Or.inr le_rfl))

theorem list_split_of_not_equal_sign_chain {L : List Letter}
    (h : ¬ L.IsChain (fun p q => p.2 = q.2)) :
    ∃ l r : List Letter, ∃ p q : Letter, p.2 ≠ q.2 ∧ L = l ++ p :: q :: r := by
  induction L with
  | nil => exact (h List.isChain_nil).elim
  | cons p ls ih =>
    cases ls with
    | nil => exact (h (List.isChain_singleton p)).elim
    | cons q r =>
      by_cases hneq : p.2 ≠ q.2
      · exact ⟨[],r,p,q,hneq,rfl⟩
      · have ht : ¬ (q :: r).IsChain (fun p q => p.2 = q.2) :=
          fun hr => h (List.isChain_cons_cons.mpr ⟨not_not.mp hneq, hr⟩)
        obtain ⟨l,u,a,b,hab,he⟩ := ih ht
        exact ⟨p::l,u,a,b,hab,congrArg (List.cons p) he⟩

theorem letter_sign_eq_head_of_chain {L : List Letter} (p : Letter)
    (h : (p :: L).IsChain (fun a b => a.2 = b.2)) :
    ∀ q ∈ p :: L, q.2 = p.2 := by
  induction L generalizing p with
  | nil => intro q hq; simpa using congrArg Prod.snd (List.mem_singleton.mp hq)
  | cons r ls ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    · have hs := List.isChain_cons_cons.mp h
      exact (ih r hs.2 q hq).trans hs.1.symm

end WP.V5.Spectral.SchulzeExact
