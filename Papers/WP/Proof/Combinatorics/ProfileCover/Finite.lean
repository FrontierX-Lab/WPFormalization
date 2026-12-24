import Papers.WP.Proof.Combinatorics.ProfileCover.Allocation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.ProfileCover
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile

/-- A genuinely finite source-profile code depending ONLY on the fixed
number B of original outside vertices, independent of g,n and cusp labels. -/
abbrev ProfileIndex (B : ℕ) :=
  Σ u0 : Fin (B+1), Σ v0 : Fin (B+1), Σ w : Fin (B+1),
    (Fin B ≃ Fin (u0.val+v0.val+w.val))

instance (B : ℕ) : Fintype (ProfileIndex B) := inferInstanceAs
  (Fintype (Σ u0 : Fin (B+1), Σ v0 : Fin (B+1), Σ w : Fin (B+1),
    (Fin B ≃ Fin (u0.val+v0.val+w.val))))

namespace ProfileIndex
variable {B : ℕ}
def one (p : ProfileIndex B) : ℕ := p.1.val
def two (p : ProfileIndex B) : ℕ := p.2.1.val
def stable (p : ProfileIndex B) : ℕ := p.2.2.1.val
def order (p : ProfileIndex B) : Fin B ≃ Fin (p.one+p.two+p.stable) := p.2.2.2

def Valid {r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q))
    (p : ProfileIndex (Finset.univ\U).card) : Prop :=
  capDegreesOf S U p.order=WP.V5.Stage1.ActualBoundaryGraph.capDegrees p.one p.two
end ProfileIndex

/-- All normal fixed-source valid profile codes, independent of genus and
number of labelled cusps. Invalid cap-degree assignments are filtered out. -/
def validProfiles {r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) :
    Finset (ProfileIndex (Finset.univ\U).card) := Finset.univ.filter (ProfileIndex.Valid S U)

/-- Construct the actual source profile index from the ORIGINAL genus
vector; no existence of a classification is assumed. -/
def actualProfileIndex {r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ)
    (hU : U.Nonempty) (hS : S.Connected) : ProfileIndex (Finset.univ\U).card := by
  have hs := actual_profile_counts S U a hU hS
  exact ⟨⟨(oneCaps S U a).card,by omega⟩,⟨(twoCaps S U a).card,by omega⟩,
    ⟨(stableOutside S U a).card,by omega⟩,actualOrder S U a hU hS⟩

theorem actualProfileIndex_valid {r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ)
    (hU : U.Nonempty) (hS : S.Connected) : ProfileIndex.Valid S U (actualProfileIndex S U a hU hS) :=
  actualOrder_capDegrees S U a hU hS

theorem actualProfileIndex_mem {r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ)
    (hU : U.Nonempty) (hS : S.Connected) : actualProfileIndex S U a hU hS∈validProfiles S U :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualProfileIndex_valid S U a hU hS⟩

theorem actualProfileIndex_allocation {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h a : Fin q → ℕ) (g : ℕ)
    (hr : ∀ i∈U, a i=h i) (he : (∑ i, a i)+r+1=g+q) :
    outsideGenus U a∈actualProfileAllocations S U (actualProfileIndex S U a hU hS).order (g-genusDeficit r q U h) :=
  actual_genus_profile_mem S hS U hU h a g hr he

end WP.V5.Stage1.ProfileCover
