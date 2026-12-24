import Papers.WP.Proof.Local.RootedCutCover.Indices

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace WP.V5.Stage1.RootedCutCover
open WP.External WP.Critical WP.V5.Local.CutSlot WP.V5.Stage1.CarrierCount

/-- SAME ordered physical incidence map, with only genera/cusps forgotten. -/
def rawSkeleton {n r : ℕ} (D : MulticurveCutData n r) : CutSkeleton r D.components := ⟨D.edgeVertex⟩

def rawRealization {n r : ℕ} (D : MulticurveCutData n r) : (rawSkeleton D).Realization D where
  vertices := Equiv.refl _
  flip := fun _ => false
  edge_eq _ _ := rfl

/-- Eligibility transports through any TRUE whole skeleton realization,
including its actual half-side reversals and all original cusp labels. -/
theorem realized_root_budget {n r : ℕ} (D : MulticurveCutData n r)
    (M : ℕ) (c : Fin D.components) (hc : c∈eligibleRoots D M)
    (R : (rawSkeleton D).Realization D) :
    2*R.genus (R.vertices c) +
      (cutCuspHistogram R.cusps (R.vertices c)+(rawSkeleton D).degree (R.vertices c))≤M+2 := by
  have hh := (eligibleRoots_isomorphism R.isomorphism M c).mpr hc
  have hb := (mem_eligibleRoots _ M _).mp hh
  have hcap : 2*R.genus (R.vertices c)+
      ((rawSkeleton D).cutData R.genus R.cusps).boundaryCount (R.vertices c)≤M+2 := hb.1
  have he := (rawSkeleton D).boundaryCount_cuspHistogram R.genus R.cusps (R.vertices c)
  simpa only [he] using hcap

/-- The code consists solely of ACTUAL incidence/root/genus/cusp data.
R is the same realization later chosen by the original orbit allocation;
this avoids silently identifying different named roots across automorphisms. -/
def encode {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ) (c : Fin D.components)
    (hc : c∈eligibleRoots D M) (hConnected : D.ConnectedWithin Finset.univ)
    (R : (rawSkeleton D).Realization D) : RootTemplate r M := by
  let k := Fintype.card (CarrierSide D c)
  let lab : Fin k≃CarrierSide D c := (Fintype.equivFin _).symm
  have hq := (eligible_cut_finite_budget D M c lab hc hConnected).2.1
  have hb := realized_root_budget D M c hc R
  exact ⟨⟨D.components,by omega⟩,D.edgeVertex,R.vertices c,
    ⟨R.genus (R.vertices c),by omega⟩,
    ⟨cutCuspHistogram R.cusps (R.vertices c),by omega⟩⟩

@[simp] theorem encode_vertices {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ)
    (c : Fin D.components) (hc : c∈eligibleRoots D M)
    (hConnected : D.ConnectedWithin Finset.univ) (R : (rawSkeleton D).Realization D) :
    (encode D M c hc hConnected R).vertices=D.components := rfl

@[simp] theorem encode_skeleton {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ)
    (c : Fin D.components) (hc : c∈eligibleRoots D M)
    (hConnected : D.ConnectedWithin Finset.univ) (R : (rawSkeleton D).Realization D) :
    (encode D M c hc hConnected R).skeleton=rawSkeleton D := rfl

@[simp] theorem encode_root {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ)
    (c : Fin D.components) (hc : c∈eligibleRoots D M)
    (hConnected : D.ConnectedWithin Finset.univ) (R : (rawSkeleton D).Realization D) :
    (encode D M c hc hConnected R).root=R.vertices c := rfl

/-- Every actual stable connected eligible rooted cut maps into the ONE
fixed finite normal template list. Source validity is DERIVED, not assumed. -/
theorem encode_valid {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ)
    (c : Fin D.components) (hc : c∈eligibleRoots D M)
    (hConnected : D.ConnectedWithin Finset.univ) (R : (rawSkeleton D).Realization D)
    (hStable : ∀v,WP.Stable (D.genus v) (D.boundaryCount v)) :
    (encode D M c hc hConnected R).Valid := by
  have hh := (eligibleRoots_isomorphism R.isomorphism M c).mpr hc
  have hb := (mem_eligibleRoots _ M _).mp hh
  have hs := R.stable hStable (R.vertices c)
  rw [CutSkeleton.boundaryCount_cuspHistogram] at hs
  change (rawSkeleton D).Connected ∧
    (∀e : Fin r,(rawSkeleton D).edgeVertex (e,0)=R.vertices c ∨
      (rawSkeleton D).edgeVertex (e,1)=R.vertices c) ∧
    WP.Stable (R.genus (R.vertices c))
      ((rawSkeleton D).degree (R.vertices c)+cutCuspHistogram R.cusps (R.vertices c)) ∧
    2*R.genus (R.vertices c)+
      ((rawSkeleton D).degree (R.vertices c)+cutCuspHistogram R.cusps (R.vertices c))≤M+2
  refine ⟨hConnected,?_,by simpa only [add_comm] using hs,?_⟩
  · intro e
    obtain ⟨b,hbe⟩ := hb.2 e
    fin_cases b
    · exact Or.inl hbe
    · exact Or.inr hbe
  · simpa only [add_comm] using realized_root_budget D M c hc R

end WP.V5.Stage1.RootedCutCover
