import Papers.WP.Proof.RandomGeometry.V5BCNative.RootChildObservation.Tail

/-! Exact ALL-side lambda gauge for each actual infinite child descendant.
The offset is the actual stored source-entry label, never set to zero. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootChildObservation
open Common HeadBlob FirstCut
open WP.V5.Brownian.BC.Geometry

lemma observation_valid_iff (c d : Code) (a p : List Bool) (L : ℝ)
    (ho : (trace c (a++p)).map (fun q => (nodeAngles c q.1,q.2))=
      ((trace d p).map (fun q => (nodeAngles d q.1,q.2))).map (fun q => (q.1,q.2+L))) :
    ValidAddress c (a++p) ↔ ValidAddress d p := by
  have he : (trace c (a++p)).isSome=(trace d p).isSome := by
    simpa using congrArg Option.isSome ho
  unfold ValidAddress
  rw [he]

lemma actual_infinite_child_valid (w v : Spine 0) (a : List Bool) (m : ℕ) (L : ℝ)
    (ha : trace (.inr w) a=some (.spine m,L))
    (ht : ∀ n : ℕ,w.val (m+n)=v.val n) (p : List Bool) :
    ValidAddress (.inr w) (a++p) ↔ ValidAddress (.inr v) p :=
  observation_valid_iff (.inr w) (.inr v) a p L
    (actual_infinite_subtree_observation w v a m L ha ht p)

lemma actual_finite_child_valid (c : Code) (a : List Bool) (t : AngleTree) (L : ℝ)
    (ha : trace c a=some (.finite t,L)) (p : List Bool) :
    ValidAddress c (a++p) ↔ ValidAddress (.inl (ComponentPruning.packAngleTree t)) p :=
  observation_valid_iff c (.inl (ComponentPruning.packAngleTree t)) a p L
    (actual_finite_subtree_observation c a t L ha p)

lemma observation_vertices (c d : Code) (a p : List Bool) (L : ℝ)
    (ho : (trace c (a++p)).map (fun q => (nodeAngles c q.1,q.2))=
      ((trace d p).map (fun q => (nodeAngles d q.1,q.2))).map (fun q => (q.1,q.2+L)))
    (hp : ValidAddress d p) :
    ∃ hs : ValidAddress c (a++p),
      vertexAngles c (addressVertex c (a++p) hs)=vertexAngles d (addressVertex d p hp) ∧
      incomingLabel c (addressVertex c (a++p) hs)=incomingLabel d (addressVertex d p hp)+L := by
  cases hd : trace d p with
  | none => simp [ValidAddress,hd] at hp
  | some y =>
    cases hc : trace c (a++p) with
    | none => simp [hc,hd] at ho
    | some x =>
      have he : (nodeAngles c x.1,x.2)=(nodeAngles d y.1,y.2+L) :=
        Option.some.inj (by simpa only [hc,hd,Option.map_some] using ho)
      have hs : ValidAddress c (a++p) := by simp [ValidAddress,hc]
      refine ⟨hs,?_,?_⟩
      · change (trace c (a++p)).bind (fun q => nodeAngles c q.1)=
          (trace d p).bind (fun q => nodeAngles d q.1)
        rw [hc,hd]
        exact congrArg Prod.fst he
      · change ((trace c (a++p)).map Prod.snd).getD 0=
          ((trace d p).map Prod.snd).getD 0+L
        rw [hc,hd]
        exact congrArg Prod.snd he

lemma vertex_lambdas_of_observation (c d : Code) (a p : List Bool) (L : ℝ)
    (ho : (trace c (a++p)).map (fun q => (nodeAngles c q.1,q.2))=
      ((trace d p).map (fun q => (nodeAngles d q.1,q.2))).map (fun q => (q.1,q.2+L)))
    (hp : ValidAddress d p) :
    ∃ hs : ValidAddress c (a++p),
      vertexAngles c (addressVertex c (a++p) hs)=vertexAngles d (addressVertex d p hp) ∧
      ∀ j : Fin 3,vertexLambdas c (addressVertex c (a++p) hs) j=
        Real.exp (L/2)*vertexLambdas d (addressVertex d p hp) j := by
  obtain ⟨hs,hangle,hlabel⟩ := observation_vertices c d a p L ho hp
  have hlambda : incomingLambda c (addressVertex c (a++p) hs)=
      Real.exp (L/2)*incomingLambda d (addressVertex d p hp) := by
    unfold incomingLambda
    rw [hlabel,show (incomingLabel d (addressVertex d p hp)+L)/2=
      L/2+incomingLabel d (addressVertex d p hp)/2 by ring,Real.exp_add]
  refine ⟨hs,hangle,?_⟩
  intro j
  simp only [vertexLambdas,hangle,hlambda]
  cases he : vertexAngles d (addressVertex d p hp) with
  | none => rfl
  | some ab =>
    split_ifs <;> ring

/-- Whole selected child, including EVERY finite off-spine descendant and
all three side lambdas. Its entry scale is exp(L/2), not an arbitrary gauge. -/
theorem actual_infinite_child_lambdas (w v : Spine 0) (a : List Bool) (m : ℕ) (L : ℝ)
    (ha : trace (.inr w) a=some (.spine m,L))
    (ht : ∀ n : ℕ,w.val (m+n)=v.val n) (p : List Bool)
    (hp : ValidAddress (.inr v) p) :
    ∃ hs : ValidAddress (.inr w) (a++p),
      vertexAngles (.inr w) (addressVertex (.inr w) (a++p) hs)=
        vertexAngles (.inr v) (addressVertex (.inr v) p hp) ∧
      ∀ j : Fin 3,vertexLambdas (.inr w) (addressVertex (.inr w) (a++p) hs) j=
        Real.exp (L/2)*vertexLambdas (.inr v) (addressVertex (.inr v) p hp) j :=
  vertex_lambdas_of_observation (.inr w) (.inr v) a p L
    (actual_infinite_subtree_observation w v a m L ha ht p) hp

/-- The finite children use their actual packed full AngleTree, including
nil; no new terminal is sampled and no validity is discarded. -/
theorem actual_finite_child_lambdas (c : Code) (a : List Bool) (t : AngleTree) (L : ℝ)
    (ha : trace c a=some (.finite t,L)) (p : List Bool)
    (hp : ValidAddress (.inl (ComponentPruning.packAngleTree t)) p) :
    ∃ hs : ValidAddress c (a++p),
      vertexAngles c (addressVertex c (a++p) hs)=
        vertexAngles (.inl (ComponentPruning.packAngleTree t))
          (addressVertex (.inl (ComponentPruning.packAngleTree t)) p hp) ∧
      ∀ j : Fin 3,vertexLambdas c (addressVertex c (a++p) hs) j=
        Real.exp (L/2)*vertexLambdas (.inl (ComponentPruning.packAngleTree t))
          (addressVertex (.inl (ComponentPruning.packAngleTree t)) p hp) j :=
  vertex_lambdas_of_observation c (.inl (ComponentPruning.packAngleTree t)) a p L
    (actual_finite_subtree_observation c a t L ha p) hp

end WP.V5.Brownian.BC.RootChildObservation
