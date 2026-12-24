import Papers.WP.Proof.Geometry.ActualFiniteCutStrictCycle
import Papers.WP.Proof.Geometry.CompactConvexBoundaryIncidence

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)

/-- Genuine supporting inequalities extend from the real original domain to its true
Klein closure; no ideal vertex is required to be an upper-half-plane image. -/
lemma affine_nonpos_on_true_relative_closure
    (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
    (L : ℂ →ᴬ[ℝ] ℝ) (hL : ∀ x ∈ fundamentalDomain Γ C o, L (klein x) ≤ 0) :
    ∀ w ∈ affineRegion f, L w ≤ 0 := by
  have hsub : klein '' fundamentalDomain Γ C o ⊆ {w | L w ≤ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hL x hx
  have hclosed : IsClosed {w | L w ≤ 0} := isClosed_le L.continuous continuous_const
  rw [← hclosure]
  exact closure_minimal hsub hclosed

lemma deck_nonpos_on_true_relative_closure
    (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f) (γ : Γ) :
    ∀ w ∈ affineRegion f, kleinDistanceForm o (γ • o) w ≤ 0 :=
  affine_nonpos_on_true_relative_closure Γ C o f hclosure (kleinComparisonAffine o (γ • o))
    (fun x hx => (dist_le_iff_klein_halfplane o (γ • o) x).mp (hx.1 γ))

variable [IsCancelSMul Γ ℍ]

/-- True two-endpoint bisectors determine the actual matrix uniquely, including ideal
endpoints. Original freeness converts actual site equality to actual matrix equality. -/
lemma nonunit_labels_eq_of_two_zero_endpoints (γ δ : Γ) (hγ : γ ≠ 1) (hδ : δ ≠ 1)
    (a b : ℂ) (hab : a ≠ b)
    (hγa : kleinDistanceForm o (γ • o) a = 0) (hγb : kleinDistanceForm o (γ • o) b = 0)
    (hδa : kleinDistanceForm o (δ • o) a = 0) (hδb : kleinDistanceForm o (δ • o) b = 0) :
    γ = δ := by
  have hn (η : Γ) (hη : η ≠ 1) : kleinDistanceForm o (η • o) (klein o) ≠ 0 := by
    intro he
    have hd := (dist_eq_iff_kleinDistanceForm_zero o (η • o) o).mpr he
    apply hη
    apply IsCancelSMul.eq_one_of_smul (x := o)
    apply dist_eq_zero.mp
    simpa only [dist_self, dist_comm] using hd.symm
  have htrans := zero_pair_transverse (kleinComparisonAffine o (γ • o)) (klein o) a b
    (hn γ hγ) hγa hγb hab
  obtain ⟨t, ht, he⟩ := affine_zero_pair_proportional
    (kleinComparisonAffine o (γ • o)) (kleinComparisonAffine o (δ • o))
    (klein o) a b htrans.1 htrans.2 hγa hγb hδa hδb (hn γ hγ) (hn δ hδ)
  have hqo : γ • o ≠ o := fun hh => hγ (IsCancelSMul.eq_one_of_smul hh)
  exact IsCancelSMul.right_cancel γ δ o
    (kleinDistanceForm_site_rigidity o (γ • o) (δ • o) t ht hqo he)

/-- An actual supporting halfplane containing BOTH original sites cannot be their
nontrivial distance bisector on a whole genuine chord. -/
lemma supported_chord_not_nonunit_bisector (γ : Γ) (hγ : γ ≠ 1)
    (L : ℂ →ᴬ[ℝ] ℝ) (a b : ℂ) (hab : a ≠ b)
    (hLa : L a = 0) (hLb : L b = 0)
    (hLc : L (klein o) < 0) (hLsite : L (klein (γ • o)) ≤ 0)
    (hγa : kleinDistanceForm o (γ • o) a = 0)
    (hγb : kleinDistanceForm o (γ • o) b = 0) : False := by
  have hsite : γ • o ≠ o := fun he => hγ (IsCancelSMul.eq_one_of_smul he)
  have hAc : kleinDistanceForm o (γ • o) (klein o) < 0 := by
    have hpos := kleinDistanceForm_at_site_pos (γ • o) o (Ne.symm hsite)
    rw [kleinDistanceForm_swap] at hpos
    exact neg_pos.mp hpos
  have htrans := zero_pair_transverse L (klein o) a b hLc.ne hLa hLb hab
  obtain ⟨t, _ht, he⟩ := affine_zero_pair_proportional L (kleinComparisonAffine o (γ • o))
    (klein o) a b htrans.1 htrans.2 hLa hLb hγa hγb hLc.ne hAc.ne
  simp only [kleinComparisonAffine_apply] at he
  have ht : 0 < t := by
    have hh := he (klein o)
    by_contra! hn
    have hp := mul_nonneg_of_nonpos_of_nonpos hn hAc.le
    rw [← hh] at hp
    exact hLc.not_ge hp
  rw [he] at hLsite
  exact (mul_pos ht (kleinDistanceForm_at_site_pos o (γ • o) hsite)).not_ge hLsite

end WP.Geometry.HyperbolicModel.ConvexDomain
