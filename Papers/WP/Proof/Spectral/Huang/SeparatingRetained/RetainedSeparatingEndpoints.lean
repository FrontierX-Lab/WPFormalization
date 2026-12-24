import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingBookkeeping
import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingRecordCount

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup

abbrev SmallSeparatingEndpoint (R : ℕ) :=
  {ha : Fin (R+3) × Fin (R+3) //
    3 ≤ 2*(ha.1:ℕ)+(ha.2:ℕ)+1 ∧ 2*(ha.1:ℕ)+(ha.2:ℕ)-1 ≤ R}
abbrev OrderedRetainedEndpoint (R : ℕ) := Fin 2 × SmallSeparatingEndpoint R
abbrev AvailableRetainedEndpoint (R n : ℕ) :=
  {e : OrderedRetainedEndpoint R // (e.2.val.2:ℕ) ≤ n}
abbrev RetainedSeparatingAllocation (R g n : ℕ) :=
  {q : SeparatingAllocation g n // separatingDeficit q ≤ R}
instance (R : ℕ) : Fintype (SmallSeparatingEndpoint R) := Fintype.ofFinite _
instance (R n : ℕ) : Fintype (AvailableRetainedEndpoint R n) := Fintype.ofFinite _
instance (R g n : ℕ) : Fintype (RetainedSeparatingAllocation R g n) := Fintype.ofFinite _

lemma unique_small_side {R g n : ℕ} (hN : 2*R < ambientFactorialIndex g n)
    (q : SeparatingAllocation g n) :
    ¬(2*(q.val.1:ℕ)+(q.val.2:ℕ)-1 ≤ R ∧
      2*(g-q.val.1)+(n-q.val.2)-1 ≤ R) := by
  have hi := q.val.1.isLt
  have ha := q.val.2.isLt
  have hl := q.property.1
  have hr := q.property.2
  unfold ambientFactorialIndex at hN
  omega

/-- The side bit records the original ordered placement of the unique small side. -/
def retainedEndpointCode {R g n : ℕ} (q : RetainedSeparatingAllocation R g n) :
    AvailableRetainedEndpoint R n := by
  have hi := q.val.val.1.isLt
  have ha := q.val.val.2.isLt
  have hl := q.val.property.1
  have hr := q.val.property.2
  have hd := q.property
  unfold separatingDeficit at hd
  by_cases h : 2*(q.val.val.1:ℕ)+(q.val.val.2:ℕ)-1 ≤ R
  · exact ⟨⟨0,⟨⟨⟨q.val.val.1,by omega⟩,⟨q.val.val.2,by omega⟩⟩,hl,h⟩⟩,by dsimp only; omega⟩
  · have h' : 2*(g-q.val.val.1)+(n-q.val.val.2)-1 ≤ R := by omega
    exact ⟨⟨1,⟨⟨⟨g-q.val.val.1,by omega⟩,⟨n-q.val.val.2,by omega⟩⟩,hr,h'⟩⟩,by dsimp only; omega⟩

/-- Reconstruct the actual ordered allocation, retaining its original genus and cusp counts. -/
def retainedEndpointAllocation {R g n : ℕ} (hg : R+3 ≤ g)
    (e : AvailableRetainedEndpoint R n) : RetainedSeparatingAllocation R g n := by
  have hh := e.val.2.val.1.isLt
  have ha := e.val.2.val.2.isLt
  have hs := e.val.2.property.1
  have hd := e.val.2.property.2
  have hn := e.property
  by_cases h : e.val.1=0
  · refine ⟨⟨⟨⟨e.val.2.val.1,by omega⟩,⟨e.val.2.val.2,by omega⟩⟩,hs,?_⟩,?_⟩
    · dsimp only; omega
    · exact (min_le_left _ _).trans hd
  · refine ⟨⟨⟨⟨g-e.val.2.val.1,by omega⟩,⟨n-e.val.2.val.2,by omega⟩⟩,?_,?_⟩,?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · change min (2*(g-e.val.2.val.1)+(n-e.val.2.val.2)-1)
        (2*(g-(g-e.val.2.val.1))+(n-(n-e.val.2.val.2))-1) ≤ R
      have he : 2*(g-(g-e.val.2.val.1))+(n-(n-e.val.2.val.2))-1 =
          2*(e.val.2.val.1:ℕ)+(e.val.2.val.2:ℕ)-1 := by omega
      rw [he]
      exact (min_le_right _ _).trans hd

lemma retainedEndpointAllocation_code {R g n : ℕ} (hg : R+3 ≤ g)
    (q : RetainedSeparatingAllocation R g n) :
    retainedEndpointAllocation hg (retainedEndpointCode q) = q := by
  have hi := q.val.val.1.isLt
  have ha := q.val.val.2.isLt
  by_cases h : 2*(q.val.val.1:ℕ)+(q.val.val.2:ℕ)-1 ≤ R
  · apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;>
      simp [retainedEndpointAllocation,retainedEndpointCode,h]
  · apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;>
      simp [retainedEndpointAllocation,retainedEndpointCode,h] <;> omega

lemma retainedEndpointCode_allocation {R g n : ℕ} (hg : R+3 ≤ g)
    (hN : 2*R < ambientFactorialIndex g n) (e : AvailableRetainedEndpoint R n) :
    retainedEndpointCode (retainedEndpointAllocation hg e) = e := by
  have hh := e.val.2.val.1.isLt
  have ha := e.val.2.val.2.isLt
  have hs := e.val.2.property.1
  have hd := e.val.2.property.2
  have hn := e.property
  by_cases h : e.val.1=0
  · apply Subtype.ext
    apply Prod.ext
    · simp [retainedEndpointCode,retainedEndpointAllocation,h,hd]
    · apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;>
        simp [retainedEndpointCode,retainedEndpointAllocation,h,hd]
  · have hside : e.val.1=1 := by apply Fin.ext; have hi := e.val.1.isLt; omega
    have hlarge : ¬2*(g-e.val.2.val.1)+(n-e.val.2.val.2)-1 ≤ R := by
      have hu := unique_small_side hN (retainedEndpointAllocation hg e).val
      simp only [retainedEndpointAllocation,h,↓reduceDIte] at hu
      have he : 2*(g-(g-e.val.2.val.1))+(n-(n-e.val.2.val.2))-1 =
          2*(e.val.2.val.1:ℕ)+(e.val.2.val.2:ℕ)-1 := by omega
      rw [he] at hu
      tauto
    apply Subtype.ext
    apply Prod.ext
    · simp [retainedEndpointCode,retainedEndpointAllocation,hlarge,hside]
    · apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;>
        simp [retainedEndpointCode,retainedEndpointAllocation,h,hlarge] <;> omega

def retainedSeparatingEquiv {R g n : ℕ} (hg : R+3 ≤ g)
    (hN : 2*R < ambientFactorialIndex g n) :
    RetainedSeparatingAllocation R g n ≃ AvailableRetainedEndpoint R n where
  toFun := retainedEndpointCode
  invFun := retainedEndpointAllocation hg
  left_inv := retainedEndpointAllocation_code hg
  right_inv := retainedEndpointCode_allocation hg hN

/-- Literal original ordered genus and cusp coordinates. -/
lemma retainedEndpointAllocation_coordinates {R g n : ℕ} (hg : R+3 ≤ g)
    (e : AvailableRetainedEndpoint R n) :
    ((retainedEndpointAllocation hg e).val.val.1:ℕ) =
      (if e.val.1=0 then (e.val.2.val.1:ℕ) else g-e.val.2.val.1) ∧
    ((retainedEndpointAllocation hg e).val.val.2:ℕ) =
      (if e.val.1=0 then (e.val.2.val.2:ℕ) else n-e.val.2.val.2) := by
  unfold retainedEndpointAllocation
  split_ifs <;> exact ⟨rfl,rfl⟩

lemma retainedEndpoint_components_stable {R g n : ℕ} (hg : R+3 ≤ g)
    (e : AvailableRetainedEndpoint R n) :
    Stable e.val.2.val.1 (e.val.2.val.2+1) ∧
      Stable (g-e.val.2.val.1) (n-e.val.2.val.2+1) := by
  have hh := e.val.2.val.1.isLt
  have ha := e.property
  have hs := e.val.2.property.1
  have hd := e.val.2.property.2
  unfold Stable
  omega

lemma retainedEndpointAllocation_deficit {R g n : ℕ} (hg : R+3 ≤ g)
    (e : AvailableRetainedEndpoint R n) :
    separatingDeficit (retainedEndpointAllocation hg e).val =
      2*(e.val.2.val.1:ℕ)+(e.val.2.val.2:ℕ)-1 := by
  have hh := e.val.2.val.1.isLt
  have ha := e.property
  have hs := e.val.2.property.1
  have hd := e.val.2.property.2
  unfold retainedEndpointAllocation
  split_ifs <;> dsimp only [separatingDeficit] <;> omega

end WP.V5.Spectral.RetainedProof
