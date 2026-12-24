import Papers.WP.Proof.Spectral.Huang.Records.RecordLabels

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

def blockLengths {k : ℕ} {p : CarrierPattern k} (B : p.Block) (x : Fin k→ℝ) : Fin B.val.card→ℝ :=
  fun j => x (B.val.orderEmbOfFin rfl j)

lemma complementary_lengths_block {k : ℕ} {p : CarrierPattern k} {g n h a : ℕ}
    (q : ComplementaryAllocation p g n h a) (B : p.Block) (x : Fin k→ℝ) :
    complementaryBoundaryLengths q B x=carrierBoundaryLengths (q.cusps B) (blockLengths B x) := rfl

def smallVolume {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (c : RetainedRecord p h a R)
    (B : p.Block) (x : Fin k→ℝ) : ℝ :=
  wpVolume G (c.val.genus B) (c.val.cusps B+B.val.card)
    (carrierBoundaryLengths (c.val.cusps B) (blockLengths B x))

def largeVolume {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (c : RetainedRecord p h a R)
    (g n : ℕ) (x : Fin k→ℝ) : ℝ :=
  wpVolume G (g-c.val.shift h) (n-c.val.outside a+c.val.star.val.card)
    (carrierBoundaryLengths (n-c.val.outside a) (blockLengths c.val.star x))

/-- Exact prefactor: one falling factorial, actual carrier volume and actual
small-component volumes. It is independent of ambient genus. -/
def recordPrefactor {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (c : RetainedRecord p h a R)
    (n : ℕ) (x : Fin k→ℝ) : ℝ :=
  (n.descFactorial (c.val.outside a):ℝ)/((a.factorial:ℝ)*∏B:p.Block,((c.val.cusps B).factorial:ℝ))*
    wpVolume G h (a+k) (carrierBoundaryLengths a x)*
      ∏B∈univ.erase c.val.star,smallVolume G c B x

lemma reconstructed_component_volume_small {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (c : RetainedRecord p h a R)
    (g n : ℕ) (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n)
    (B : p.Block) (hb : B≠c.val.star) (x : Fin k→ℝ) :
    wpVolume G ((reconstruct c g n hg hn).genus B)
      ((reconstruct c g n hg hn).cusps B+B.val.card)
      (complementaryBoundaryLengths (reconstruct c g n hg hn) B x)=smallVolume G c B x := by
  rw [complementary_lengths_block]
  change wpVolume G (reconstructedGenus c g B) (reconstructedCusps c n B+B.val.card)
    (carrierBoundaryLengths (reconstructedCusps c n B) (blockLengths B x))=_
  have hgB : reconstructedGenus c g B=c.val.genus B := ite_eq_right hb
  have hnB : reconstructedCusps c n B=c.val.cusps B := ite_eq_right hb
  rw [hgB,hnB]
  rfl

lemma reconstructed_component_volume_large {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (c : RetainedRecord p h a R)
    (g n : ℕ) (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n) (x : Fin k→ℝ) :
    wpVolume G ((reconstruct c g n hg hn).genus c.val.star)
      ((reconstruct c g n hg hn).cusps c.val.star+c.val.star.val.card)
      (complementaryBoundaryLengths (reconstruct c g n hg hn) c.val.star x)=largeVolume G c g n x := by
  rw [complementary_lengths_block]
  change wpVolume G (reconstructedGenus c g c.val.star)
    (reconstructedCusps c n c.val.star+c.val.star.val.card)
    (carrierBoundaryLengths (reconstructedCusps c n c.val.star) (blockLengths c.val.star x))=_
  have hgB : reconstructedGenus c g c.val.star=g-c.val.shift h := ite_eq_left rfl
  have hnB : reconstructedCusps c n c.val.star=n-c.val.outside a := ite_eq_left rfl
  rw [hgB,hnB]
  rfl

lemma reconstructed_volume_product {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (c : RetainedRecord p h a R)
    (g n : ℕ) (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n) (x : Fin k→ℝ) :
    (∏B:p.Block,wpVolume G ((reconstruct c g n hg hn).genus B)
      ((reconstruct c g n hg hn).cusps B+B.val.card)
      (complementaryBoundaryLengths (reconstruct c g n hg hn) B x)) =
      largeVolume G c g n x*(∏B∈univ.erase c.val.star,smallVolume G c B x) := by
  classical
  rw [←prod_erase_mul univ _ (mem_univ c.val.star),reconstructed_component_volume_large G c g n hg hn x]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro B hB
  exact reconstructed_component_volume_small G c g n hg hn B (mem_erase.mp hB).1 x

/-- Literal Huang retained-record factorization. All volumes and boundary
vectors are the actual same G objects; no retained identity is postulated. -/
theorem reconstructed_boundary_weight {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (c : RetainedRecord p h a R)
    (g n : ℕ) (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n) (x : Fin k→ℝ) :
    labeledBoundaryWeight G (reconstruct c g n hg hn) x=
      recordPrefactor G c n x*(largeVolume G c g n x/cuspVolume G g n) := by
  unfold labeledBoundaryWeight
  rw [Nat.cast_prod]
  rw [reconstructed_label_factor c g n hg hn,reconstructed_volume_product G c g n hg hn x]
  unfold recordPrefactor
  ring

end WP.V5.Spectral.RetainedProof
