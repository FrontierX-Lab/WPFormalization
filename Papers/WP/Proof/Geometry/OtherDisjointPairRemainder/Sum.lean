import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Skeleton
import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Leading
import Papers.WP.Proof.Critical.CutFiniteSkeletonCover
import Papers.WP.Proof.Critical.CutBadTupleCoverIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe uu vv ww zz
namespace WP.V5.Stage1.OtherDisjointPairs
open Set Filter WP.External WP.Critical WP.Critical.CutGraphOrbits

/-- A fixed finite cover of ALL original ordered two-edge incidence graphs
and ALL their named vertex partitions. This includes parallel edges and
loops; no asymptotic conclusion is stored in this numerical index. -/
abbrev ProfileIndex := ΣQ : Fin 4,Σu : Fin 4,Σv : Fin 4,Σw : Fin 4,
  CutSkeleton 2 Q.val×CutVertexPartition Q.val u.val v.val w.val
namespace ProfileIndex
abbrev Q (I : ProfileIndex) := I.1.val
abbrev u (I : ProfileIndex) := I.2.1.val
abbrev v (I : ProfileIndex) := I.2.2.1.val
abbrev w (I : ProfileIndex) := I.2.2.2.1.val
abbrev skeleton (I : ProfileIndex) : CutSkeleton 2 I.Q := I.2.2.2.2.1
abbrev partition (I : ProfileIndex) : CutVertexPartition I.Q I.u I.v I.w := I.2.2.2.2.2

def Good (I : ProfileIndex) : Prop := I.skeleton.Connected ∧
  (∀i,I.skeleton.degree (I.partition.oneVertex i)=1) ∧
  (∀i,I.skeleton.degree (I.partition.twoVertex i)=2) ∧ I.u≤I.w
end ProfileIndex
abbrev GoodProfile := {I : ProfileIndex // I.Good}

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{uu,vv} P}
  {H : HyperbolicCurveGeometry.{uu,vv,ww} G} (T : MulticurveTopology.{uu,vv,ww,zz} G H)
  {g n : ℕ}

def profileOrbits (I : GoodProfile) (g n : ℕ) :
    Finset (Orbits T I.val.skeleton (g:=g) (n:=n)) := by
  classical
  letI : Finite (Orbits T I.val.skeleton (g:=g) (n:=n)) :=
    Finite.of_injective (boundedAllocation T I.val.skeleton) (boundedAllocation_injective T I.val.skeleton)
  letI := Fintype.ofFinite (Orbits T I.val.skeleton (g:=g) (n:=n))
  exact Finset.univ.filter (fun o => PartitionAdmissible I.val.skeleton I.val.partition
    (boundedAllocation T I.val.skeleton o))

lemma mem_profileOrbits (I : GoodProfile) (g n : ℕ) (q : Orbits T I.val.skeleton (g:=g) (n:=n)) :
    q∈profileOrbits T I g n ↔ PartitionAdmissible I.val.skeleton I.val.partition
      (boundedAllocation T I.val.skeleton q) := by
  simp only [profileOrbits,Finset.mem_filter,Finset.mem_univ,true_and]

/-- ALL actual non-star orbits belong to this finite cover. The chosen
skeleton marking may relabel vertices and flip sides, so the partition is
transported through that exact marking rather than assumed identical. -/
theorem nonstar_orbit_profile (hg : 3≤g) (o : T.Orbit g n 2)
    (hnot : ¬∃k : Fin 2→ℕ,∃f : WP.RandomGeometry.PlanarLabelBlocks n 2 k,
      Nonempty (MulticurveCutData.Isomorphism
        (WP.RandomGeometry.generalPlanarStarCut g n 2 k f) (T.cut o))) :
    ∃I : GoodProfile,∃q : Orbits T I.val.skeleton (g:=g) (n:=n),
      q.val=o ∧ q∈profileOrbits T I g n := by
  let D := T.cut o
  have hc := T.cut_connected o
  have hQ := components_bounds D hc
  let S := CutGraphData.actualSkeleton D
  let q : Orbits T S (g:=g) (n:=n) := ⟨o,⟨CutGraphData.actualSkeletonRealization D⟩⟩
  let R := CutGraphData.canonicalPartition D
  have hf := CutGraphData.canonicalPartition_fits D (by norm_num) hc
  have hcounts := CutGraphData.canonicalPartition_counts_le D
  have hu := nonstar_profile_subleading D hg hc (T.cut_euler o) R hf hnot
  let A := realization T S q
  let R' := R.transport A.vertices
  have hfit : FitsPartition S R' (boundedAllocation T S q) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i
      rw [CutVertexPartition.transport_oneVertex,←A.degree_eq]
      exact (hf.1 i).2
    · intro i
      rw [CutVertexPartition.transport_twoVertex,←A.degree_eq]
      exact (hf.2.1 i).2
    · intro i
      change A.genus (R'.oneVertex i)=0
      simpa only [R',CutVertexPartition.transport_oneVertex,CutSkeleton.Realization.genus,
        Equiv.symm_apply_apply] using (hf.1 i).1
    · intro i
      change A.genus (R'.twoVertex i)=0
      simpa only [R',CutVertexPartition.transport_twoVertex,CutSkeleton.Realization.genus,
        Equiv.symm_apply_apply] using (hf.2.1 i).1
    · intro i
      change Stable (A.genus (R'.stableVertex i)) (S.degree (R'.stableVertex i))
      simp only [R',CutVertexPartition.transport_stableVertex,CutSkeleton.Realization.genus,
        Equiv.symm_apply_apply]
      rw [←A.degree_eq]
      exact hf.2.2 i
  let I : ProfileIndex := ⟨⟨D.components,by omega⟩,⟨CutGraphData.oneCount D,by omega⟩,
    ⟨CutGraphData.twoCount D,by omega⟩,⟨CutGraphData.baseStableCount D,by omega⟩,S,R'⟩
  have hI : I.Good := ⟨CutGraphData.actualSkeleton_connected D hc,hfit.1,hfit.2.1,hu⟩
  exact ⟨⟨I,hI⟩,q,rfl,(mem_profileOrbits T ⟨I,hI⟩ g n q).mpr hfit.2.2⟩

/-- Every fixed profile contributes O(g) uniformly over the full physical
box. All genera and all original cusp labels have already been summed. -/
theorem profile_volume_linear_bound (I : GoodProfile)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) :
    ∃C : ℝ,0<C ∧ ∀ᶠj in atTop,∀x : Fin 2→ℝ,(∀i,x i∈Icc (0 : ℝ) L) →
      (∑o∈profileOrbits T I (gs j) (ns j),(T.cut o.val).volumeProduct G x)/
        cuspVolume G (gs j) (ns j)≤C*(gs j : ℝ) := by
  obtain ⟨C,hC,hb⟩ := partition_volume_linear_bound P G I.val.skeleton I.val.partition
    I.property.1 I.property.2.1 I.property.2.2.1 (by change I.val.1.val≤3;omega)
    I.property.2.2.2 gs ns hg lam hlam hd L hL
  refine ⟨C,hC,?_⟩
  filter_upwards [hg.eventually_ge_atTop 3,hb] with j hgj hj
  intro x hx
  have hsum := orbit_volume_sum_le P G T I.val.skeleton I.val.partition hgj
    (by change I.val.1.val≤3;omega) (profileOrbits T I (gs j) (ns j))
    (fun o ho => (mem_profileOrbits T I (gs j) (ns j) o).mp ho) x (fun i => (hx i).1)
  exact (div_le_div_of_nonneg_right hsum ENNReal.toReal_nonneg).trans (hj x hx)

/-- Complement of the actual ordered two-cap star, among original
ordered disjoint cut orbits. No graph class is omitted. -/
def Nonstar (o : T.Orbit g n 2) : Prop :=
  ¬∃k : Fin 2→ℕ,∃f : WP.RandomGeometry.PlanarLabelBlocks n 2 k,
    Nonempty (MulticurveCutData.Isomorphism
      (WP.RandomGeometry.generalPlanarStarCut g n 2 k f) (T.cut o))

abbrev Orbit (g n : ℕ) := {o : T.Orbit g n 2 // Nonstar T o}
instance : Fintype (Orbit T g n) := inferInstanceAs (Fintype (Subtype _))
abbrev ProfileOrbitIndex (g n : ℕ) := ΣI : GoodProfile,↥(profileOrbits T I g n)

lemma exists_orbitProfileLift (hg : 3≤g) (o : Orbit T g n) :
    ∃z : ProfileOrbitIndex T g n,z.2.val.val=o.val := by
  obtain ⟨I,q,hq,hmem⟩ := nonstar_orbit_profile T hg o.val o.property
  exact ⟨⟨I,⟨q,hmem⟩⟩,hq⟩

def orbitProfileLift (hg : 3≤g) (o : Orbit T g n) : ProfileOrbitIndex T g n :=
  Classical.choose (exists_orbitProfileLift T hg o)

lemma orbitProfileLift_original (hg : 3≤g) (o : Orbit T g n) :
    (orbitProfileLift T hg o).2.val.val=o.val :=
  Classical.choose_spec (exists_orbitProfileLift T hg o)

lemma orbitProfileLift_injective (hg : 3≤g) : Function.Injective (orbitProfileLift T (n:=n) hg) := by
  intro o p he
  apply Subtype.ext
  have hh := congrArg (fun z : ProfileOrbitIndex T g n => z.2.val.val) he
  simpa only [orbitProfileLift_original] using hh

/-- Exact finite original-orbit injection into the fixed incidence/profile
cover. The cover may overcount, so only nonnegative actual volumes are added. -/
theorem orbit_volume_sum_cover (hg : 3≤g) (x : Fin 2→ℝ) :
    (∑o : Orbit T g n,(T.cut o.val).volumeProduct G x)≤
      ∑I : GoodProfile,∑q∈profileOrbits T I g n,(T.cut q.val).volumeProduct G x := by
  let W : ProfileOrbitIndex T g n→ℝ := fun z => (T.cut z.2.val.val).volumeProduct G x
  calc
    _ = ∑o : Orbit T g n,W (orbitProfileLift T hg o) := by
      apply Finset.sum_congr rfl
      intro o _
      dsimp only [W]
      rw [orbitProfileLift_original]
    _ = ∑z∈Finset.univ.image (orbitProfileLift T hg),W z :=
      (Finset.sum_image (fun o _ p _ he => orbitProfileLift_injective T hg he)).symm
    _ ≤ ∑z : ProfileOrbitIndex T g n,W z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => volume_nonnegative P G _ x)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro I _
      exact Finset.sum_coe_sort (profileOrbits T I g n)
        (fun q : Orbits T I.val.skeleton (g:=g) (n:=n) => (T.cut q.val).volumeProduct G x)

/-- COMPLETE remaining ordered-disjoint physical cut volume sum is O(g)
at positive density. The fixed finite cover includes two-vertex parallel
and loop+bridge graphs, every three-vertex path, and the already harmless
one-vertex double loop. Only the genuine two-planar-cap stars are removed. -/
theorem total_volume_linear_bound (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) :
    ∃C : ℝ,0<C ∧ ∀ᶠj in atTop,∀x : Fin 2→ℝ,(∀i,x i∈Icc (0 : ℝ) L) →
      (∑o : Orbit T (gs j) (ns j),(T.cut o.val).volumeProduct G x)/
        cuspVolume G (gs j) (ns j)≤C*(gs j : ℝ) := by
  choose C hC hbound using fun I : GoodProfile => profile_volume_linear_bound T I gs ns hg lam hlam hd L hL
  let D : ℝ := 1+∑I : GoodProfile,C I
  have hD : 0<D := by
    dsimp only [D]
    have hh : 0≤∑I : GoodProfile,C I := Finset.sum_nonneg (fun I _ => (hC I).le)
    linarith
  refine ⟨D,hD,?_⟩
  filter_upwards [hg.eventually_ge_atTop 3,Filter.eventually_all.mpr hbound] with j hgj hj
  intro x hx
  calc
    _ ≤ (∑I : GoodProfile,∑q∈profileOrbits T I (gs j) (ns j),(T.cut q.val).volumeProduct G x)/
        cuspVolume G (gs j) (ns j) :=
      div_le_div_of_nonneg_right (orbit_volume_sum_cover T hgj x) ENNReal.toReal_nonneg
    _ = ∑I : GoodProfile,(∑q∈profileOrbits T I (gs j) (ns j),(T.cut q.val).volumeProduct G x)/
        cuspVolume G (gs j) (ns j) := Finset.sum_div _ _ _
    _ ≤ ∑I : GoodProfile,C I*(gs j : ℝ) := Finset.sum_le_sum (fun I _ => hj I x hx)
    _ = (∑I : GoodProfile,C I)*(gs j : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ D*(gs j : ℝ) := by dsimp only [D];nlinarith [show (0 : ℝ)≤(gs j : ℝ) from Nat.cast_nonneg (gs j)]

end WP.V5.Stage1.OtherDisjointPairs
