import BorelGraphMission.KernelFinite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max

/-! The regular critical-graph case of Brooks's theorem. -/

set_option autoImplicit false

namespace BorelGraphMission

open Finset Set
open scoped Classical

universe u

private def ProperOn {X : Type u} (G : SimpleGraph X) (S : Set X) {k : ℕ}
    (c : X → Fin k) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y

private def ColorableOn {X : Type u} (G : SimpleGraph X) (S : Set X) (k : ℕ) : Prop :=
  ∃ c : X → Fin k, ProperOn G S c

private theorem colorableOn_univ {X : Type u} (G : SimpleGraph X) (k : ℕ) :
    ColorableOn G univ k ↔ G.Colorable k :=
  ⟨fun ⟨c, hc⟩ => ⟨SimpleGraph.Coloring.mk c (hc (mem_univ _) (mem_univ _))⟩,
    fun ⟨c⟩ => ⟨c, fun _ _ _ _ h => c.valid h⟩⟩

private theorem properOn_update {X : Type u} {G : SimpleGraph X} {S : Set X} {k : ℕ}
    {c : X → Fin k} (hc : ProperOn G S c) {v : X} (hv : v ∉ S) {i : Fin k}
    (hi : ∀ w ∈ S, G.Adj v w → i ≠ c w) :
    ProperOn G (insert v S) (Function.update c v i) := by
  intro x y hx hy hxy
  rcases hx with rfl | hx
  · have hn := G.ne_of_adj hxy
    have hys : y ∈ S := hy.resolve_left hn.symm
    simpa [Function.update_of_ne hn.symm] using hi y hys hxy
  · have hxv : x ≠ v := fun h => hv (h ▸ hx)
    rcases hy with rfl | hy
    · simpa [Function.update_of_ne hxv, ne_comm] using hi x hx hxy.symm
    · have hyv : y ≠ v := fun h => hv (h ▸ hy)
      simpa [Function.update_of_ne hxv, Function.update_of_ne hyv] using hc hx hy hxy

private theorem properOn_update_of_mem {X : Type u} {G : SimpleGraph X} {S : Set X}
    {k : ℕ} {c : X → Fin k} (hc : ProperOn G S c) {v : X} (hv : v ∈ S) {i : Fin k}
    (hi : ∀ w ∈ S, G.Adj v w → i ≠ c w) :
    ProperOn G S (Function.update c v i) := by
  have h := properOn_update (S := S \ {v}) (fun _ _ hx hy => hc hx.1 hy.1)
    (by simp) (fun w hw => hi w hw.1)
  rwa [Set.insert_diff_singleton, Set.insert_eq_of_mem hv] at h

private theorem exists_palette_outside {X : Type u} [Finite X]
    {S : Set X} {k : ℕ} (c : X → Fin k) (h : S.ncard < k) :
    ∃ i : Fin k, ∀ y ∈ S, i ≠ c y := by
  letI := Fintype.ofFinite S
  have h' : Fintype.card S < Fintype.card (Fin k) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_fin]
    exact h
  by_contra! hno
  have hs : Function.Surjective (fun y : S => c y.val) := fun i => by
    obtain ⟨y, hy, h⟩ := hno i
    exact ⟨⟨y, hy⟩, h.symm⟩
  exact h'.not_ge (Fintype.card_le_of_surjective _ hs)

private theorem exists_palette_outside_and_ne {X : Type u} [Finite X]
    {S : Set X} {k : ℕ} (c : X → Fin k) (j : Fin k) (h : S.ncard + 1 < k) :
    ∃ i : Fin k, i ≠ j ∧ ∀ y ∈ S, i ≠ c y := by
  let T : Set (Fin k) := insert j (c '' S)
  have hT : T.ncard < k :=
    ((ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_image_le (s := S) (f := c)) 1)).trans_lt h
  obtain ⟨i, hi⟩ := exists_palette_outside (S := T) id hT
  exact ⟨i, hi _ (Or.inl rfl), fun y hy => hi _ (Or.inr (mem_image_of_mem _ hy))⟩

private theorem properOn_merge {X : Type u} {G : SimpleGraph X} {k : ℕ}
    {L R : Set X} {left right : X → Fin k}
    (hL : ProperOn G L left) (hR : ProperOn G R right)
    (hcross : ∀ x ∈ L \ R, ∀ y ∈ R \ L, ¬ G.Adj x y)
    (hagree : ∀ x ∈ L ∩ R, left x = right x) :
    ProperOn G (L ∪ R) (fun x => if x ∈ L then left x else right x) := by
  intro x y hx hy hxy
  by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L <;> simp only [hxL, hyL, if_true, if_false]
  · exact hL hxL hyL hxy
  · have hyR := hy.resolve_left hyL
    by_cases hxR : x ∈ R
    · rw [hagree x ⟨hxL, hxR⟩]
      exact hR hxR hyR hxy
    · exact (hcross x ⟨hxL, hxR⟩ y ⟨hyR, hyL⟩ hxy).elim
  · have hxR := hx.resolve_left hxL
    by_cases hyR : y ∈ R
    · rw [hagree y ⟨hyL, hyR⟩]
      exact hR hxR hyR hxy
    · exact (hcross y ⟨hyL, hyR⟩ x ⟨hxR, hxL⟩ hxy.symm).elim
  · exact hR (hx.resolve_left hxL) (hy.resolve_left hyL) hxy


private def coloredNeighbors {X : Type u} (G : SimpleGraph X) (S : Set X) (x : X) : Set X :=
  {y | y ∈ S ∧ G.Adj x y}

private theorem properOn_permute {X : Type u} {G : SimpleGraph X} {S : Set X}
    {k : ℕ} {c : X → Fin k} (hc : ProperOn G S c) (e : Equiv.Perm (Fin k)) :
    ProperOn G S (e ∘ c) :=
  fun _ _ hx hy hxy he => hc hx hy hxy (e.injective he)

private theorem palette_permute_pair {k : ℕ} {a b u v : Fin k}
    (heq : a = b ↔ u = v) :
    ∃ e : Equiv.Perm (Fin k), e a = u ∧ e b = v := by
  let e := Equiv.swap a u
  have he : e a = u := Equiv.swap_apply_left a u
  by_cases hab : a = b
  · have huv := heq.mp hab
    exact ⟨e, he, hab ▸ huv ▸ he⟩
  · have huv := fun h => hab (heq.mpr h)
    have hbu : e b ≠ u := fun h => hab (e.injective (he.trans h.symm))
    refine ⟨e.trans (Equiv.swap (e b) v), ?_, Equiv.swap_apply_left _ _⟩
    change Equiv.swap (e b) v (e a) = u
    rw [he, Equiv.swap_apply_of_ne_of_ne hbu.symm huv]

private theorem properOn_distinct_of_small_degree {X : Type u} [Finite X]
    {G : SimpleGraph X} {S : Set X} {k : ℕ} {a b : X}
    (hab : a ≠ b) (ha : a ∈ S) {c : X → Fin k} (hc : ProperOn G S c)
    (hsmall : (coloredNeighbors G S a).ncard + 1 < k) :
    ∃ c' : X → Fin k, ProperOn G S c' ∧ c' a ≠ c' b := by
  obtain ⟨i, hib, hi⟩ := exists_palette_outside_and_ne c (c b) hsmall
  refine ⟨Function.update c a i, properOn_update_of_mem hc ha (fun w hw hadj =>
    hi w ⟨hw, hadj⟩), ?_⟩
  simpa [Function.update_of_ne hab.symm] using hib

private theorem properOn_equal_of_small_degrees {X : Type u} [Finite X]
    {G : SimpleGraph X} {S : Set X} {k : ℕ} {a b : X}
    (hab : a ≠ b) (hnadj : ¬ G.Adj a b) (ha : a ∈ S) (hb : b ∈ S)
    {c : X → Fin k} (hc : ProperOn G S c) (hk : 3 ≤ k)
    (hsmallA : (coloredNeighbors G S a).ncard ≤ 1)
    (hsmallB : (coloredNeighbors G S b).ncard ≤ 1) :
    ∃ c' : X → Fin k, ProperOn G S c' ∧ c' a = c' b := by
  have hcard : (coloredNeighbors G S a ∪ coloredNeighbors G S b).ncard < k := by
    have h := ncard_union_le (coloredNeighbors G S a) (coloredNeighbors G S b)
    omega
  obtain ⟨i, hi⟩ := exists_palette_outside c hcard
  let d := Function.update c a i
  have hd : ProperOn G S d :=
    properOn_update_of_mem hc ha (fun w hw hadj => hi w (Or.inl ⟨hw, hadj⟩))
  refine ⟨Function.update d b i, properOn_update_of_mem hd hb (fun w hw hadj => ?_), ?_⟩
  · have hwa : w ≠ a := fun h => hnadj ((h ▸ hadj).symm)
    simpa [d, Function.update_of_ne hwa] using hi w (Or.inr ⟨hw, hadj⟩)
  · simp [d, Function.update_of_ne hab]

private theorem combine_pair_colorings {X : Type u}
    {G : SimpleGraph X} {L R : Set X} {k : ℕ} {a b : X}
    (hun : L ∪ R = univ) (hi : L ∩ R = {a, b})
    (hcross : ∀ x ∈ L \ R, ∀ y ∈ R \ L, ¬ G.Adj x y)
    {c d : X → Fin k} (hc : ProperOn G L c) (hd : ProperOn G R d)
    (hpat : d a = d b ↔ c a = c b) : ColorableOn G univ k := by
  obtain ⟨e, ea, eb⟩ := palette_permute_pair hpat
  rw [← hun]
  refine ⟨_, properOn_merge hc (properOn_permute hd e) hcross (fun x hx => ?_)⟩
  rw [hi] at hx
  rcases hx with rfl | rfl
  · exact ea.symm
  · exact eb.symm

private theorem no_pair_separator {X : Type u} [Finite X]
    {G : SimpleGraph X} {k : ℕ} (hk : 3 ≤ k)
    (hdeg : ∀ x, (G.neighborSet x).ncard = k)
    (hbad : ¬ ColorableOn G univ k)
    (hcrit : ∀ T : Set X, T ≠ univ → ColorableOn G T k)
    {a b : X} (hab : a ≠ b)
    {L R : Set X} (hun : L ∪ R = univ) (hi : L ∩ R = {a, b})
    (hL : L ≠ univ) (hR : R ≠ univ)
    (hcross : ∀ x ∈ L \ R, ∀ y ∈ R \ L, ¬ G.Adj x y) : False := by
  obtain ⟨c, hc⟩ := hcrit L hL
  obtain ⟨d, hd⟩ := hcrit R hR
  have ha : a ∈ L ∩ R := hi.symm ▸ Or.inl rfl
  have hb : b ∈ L ∩ R := hi.symm ▸ Or.inr rfl
  by_cases hadj : G.Adj a b
  · exact hbad (combine_pair_colorings hun hi hcross hc hd
      ((iff_false_intro (hd ha.2 hb.2 hadj)).trans
        (iff_false_intro (hc ha.1 hb.1 hadj)).symm))
  have hsum (x : X) (hx : x = a ∨ x = b) :
      (coloredNeighbors G L x).ncard + (coloredNeighbors G R x).ncard ≤ k := by
    have hdis : Disjoint (coloredNeighbors G L x) (coloredNeighbors G R x) := by
      refine Set.disjoint_left.mpr (fun y hy₁ hy₂ => ?_)
      have hy : y ∈ L ∩ R := ⟨hy₁.1, hy₂.1⟩
      rw [hi] at hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.irrefl hy₁.2
      · exact hadj hy₁.2
      · exact hadj hy₁.2.symm
      · exact G.irrefl hy₁.2
    rw [← ncard_union_eq hdis, ← hdeg x]
    refine ncard_le_ncard ?_ (Set.toFinite _)
    rintro y (hy | hy) <;> exact hy.2
  have hsumA := hsum a (Or.inl rfl)
  have hsumB := hsum b (Or.inr rfl)
  by_cases hLL : (coloredNeighbors G L a).ncard + 1 < k ∨
      (coloredNeighbors G L b).ncard + 1 < k
  · by_cases hRR : (coloredNeighbors G R a).ncard + 1 < k ∨
        (coloredNeighbors G R b).ncard + 1 < k
    · obtain ⟨c', hc', hcb⟩ : ∃ c' : X → Fin k, ProperOn G L c' ∧ c' a ≠ c' b := by
        rcases hLL with h₁ | h₂
        · exact properOn_distinct_of_small_degree hab ha.1 hc h₁
        · obtain ⟨e, he, hn⟩ := properOn_distinct_of_small_degree hab.symm hb.1 hc h₂
          exact ⟨e, he, hn.symm⟩
      obtain ⟨d', hd', hdb⟩ : ∃ d' : X → Fin k, ProperOn G R d' ∧ d' a ≠ d' b := by
        rcases hRR with h₁ | h₂
        · exact properOn_distinct_of_small_degree hab ha.2 hd h₁
        · obtain ⟨e, he, hn⟩ := properOn_distinct_of_small_degree hab.symm hb.2 hd h₂
          exact ⟨e, he, hn.symm⟩
      exact hbad (combine_pair_colorings hun hi hcross hc' hd'
        ((iff_false_intro hdb).trans (iff_false_intro hcb).symm))
    · push Not at hRR
      by_cases hdab : d a = d b
      · obtain ⟨c', hc', he⟩ := properOn_equal_of_small_degrees hab hadj ha.1 hb.1 hc hk
          (by omega) (by omega)
        exact hbad (combine_pair_colorings hun hi hcross hc' hd ⟨fun _ => he, fun _ => hdab⟩)
      · obtain ⟨c', hc', he⟩ := properOn_distinct_of_small_degree hab ha.1 hc (by omega)
        exact hbad (combine_pair_colorings hun hi hcross hc' hd
          ((iff_false_intro hdab).trans (iff_false_intro he).symm))
  · push Not at hLL
    by_cases hcab : c a = c b
    · obtain ⟨d', hd', he⟩ := properOn_equal_of_small_degrees hab hadj ha.2 hb.2 hd hk
        (by omega) (by omega)
      exact hbad (combine_pair_colorings hun hi hcross hc hd' ⟨fun _ => hcab, fun _ => he⟩)
    · obtain ⟨d', hd', he⟩ := properOn_distinct_of_small_degree hab ha.2 hd (by omega)
      exact hbad (combine_pair_colorings hun hi hcross hc hd'
        ((iff_false_intro he).trans (iff_false_intro hcab).symm))

private theorem induce_preconnected_of_no_separator {X : Type u} (G : SimpleGraph X)
    (S : Set X)
    (hno : ∀ L R : Set X, L ∪ R = univ → L ∩ R = S → L ≠ univ → R ≠ univ →
      (∀ x ∈ L \ R, ∀ y ∈ R \ L, ¬ G.Adj x y) → False) :
    (G.induce Sᶜ).Preconnected := by
  intro x y
  by_contra hxy
  let W : Set X := {z | ∃ hz : z ∉ S, (G.induce Sᶜ).Reachable x ⟨z, hz⟩}
  let L := S ∪ W
  let R := S ∪ Wᶜ
  have hun : L ∪ R = univ := by
    ext z
    by_cases hz : z ∈ W <;> simp [L, R, hz]
  have hin : L ∩ R = S := by
    ext z
    by_cases hz : z ∈ W <;> simp [L, R, hz]
  have hy : y.val ∉ L := fun hy =>
    hy.elim y.property (fun ⟨_, h⟩ => hxy h)
  have hx : x.val ∉ R := fun hx => hx.elim x.property (fun hw =>
    hw ⟨x.property, SimpleGraph.Reachable.rfl⟩)
  apply hno L R hun hin (fun h => hy (h.symm ▸ mem_univ _))
    (fun h => hx (h.symm ▸ mem_univ _))
  rintro z ⟨hzL, hzR⟩ w ⟨hwR, hwL⟩ hadj
  have hzW := hzL.resolve_left (fun hz => hzR (Or.inl hz))
  obtain ⟨hzS, hzx⟩ := hzW
  have hwS : w ∉ S := fun hw => hwL (Or.inl hw)
  have hreach : (G.induce Sᶜ).Reachable ⟨z, hzS⟩ ⟨w, hwS⟩ :=
    SimpleGraph.Adj.reachable hadj
  exact hwL (Or.inr ⟨hwS, hzx.trans hreach⟩)


private theorem colorable_of_pair {X : Type u} [Finite X] {G : SimpleGraph X} {k : ℕ}
    (hk : 0 < k) (hdegree : ∀ x, (G.neighborSet x).ncard = k)
    {a b r : X} (hab : a ≠ b) (hab' : ¬ G.Adj a b)
    (hra : G.Adj r a) (hrb : G.Adj r b)
    (hconnected : (G.induce ({a, b} : Set X)ᶜ).Preconnected) : ColorableOn G univ k := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite (Set X)
  let A : Set X := {a, b}
  let U : Set X := Aᶜ
  have hrA : r ∉ A := fun h => h.elim (G.ne_of_adj hra) (G.ne_of_adj hrb)
  let root : U := ⟨r, hrA⟩
  let H := G.induce U
  let rank (x : U) := H.dist x root
  have hclose (x : U) (hx : x ≠ root) :
      ∃ y : U, G.Adj x.val y.val ∧ rank y < rank x := by
    obtain ⟨p, hp⟩ := (hconnected x root).exists_walk_length_eq_dist
    change p.length = rank x at hp
    cases p with
    | nil => exact (hx rfl).elim
    | cons hxy p =>
      refine ⟨_, hxy, ?_⟩
      have hl := H.dist_le p
      simp only [SimpleGraph.Walk.length_cons] at hp
      change H.dist _ root < rank x
      omega
  let Good (S : Set X) : Prop :=
    a ∈ S ∧ b ∈ S ∧
      (∀ x y : U, x.val ∈ S → y.val ∉ S → rank y ≤ rank x) ∧
      ∃ c : X → Fin k, ProperOn G S c ∧ c a = c b
  have hA : Good A := by
    refine ⟨Or.inl rfl, Or.inr rfl, fun x _ hx _ => (x.property hx).elim, fun _ => ⟨0, hk⟩,
      ?_, rfl⟩
    intro x y hx hy hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (G.irrefl hxy).elim
    · exact (hab' hxy).elim
    · exact (hab' hxy.symm).elim
    · exact (G.irrefl hxy).elim
  let Candidates := Finset.univ.filter Good
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_max_image Candidates Set.ncard
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩⟩
  obtain ⟨ha, hb, hordered, c, hc, hsame⟩ := (Finset.mem_filter.mp hS).2
  by_contra hbad
  have hSne : S ≠ Set.univ := fun he => hbad ⟨c, he ▸ hc⟩
  have hAS : A ⊆ S := by rintro _ (rfl | rfl) <;> assumption
  obtain ⟨z, hz⟩ : Sᶜ.Nonempty := Set.nonempty_compl.mpr hSne
  let Rem : Finset U := Finset.univ.filter (fun x => x.val ∉ S)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image Rem rank
    ⟨⟨z, fun hzA => hz (hAS hzA)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have hxS : x.val ∉ S := (Finset.mem_filter.mp hx).2
  have horder' (y : U) (hy : y.val ∉ S) : rank y ≤ rank x :=
    hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  have hex : ∃ i : Fin k, ∀ y ∈ S, G.Adj x.val y → i ≠ c y := by
    by_cases hxr : x = root
    · subst x
      let N := G.neighborSet r
      letI := Fintype.ofFinite N
      have hcard : Fintype.card N = Fintype.card (Fin k) := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hdegree, Fintype.card_fin]
      have hnon : ¬ Function.Surjective (fun y : N => c y.val) := by
        intro hs
        have hi := ((Fintype.bijective_iff_surjective_and_card
          (fun y : N => c y.val)).2 ⟨hs, hcard⟩).1
        exact hab (congrArg Subtype.val (hi (a₁ := ⟨a, hra⟩) (a₂ := ⟨b, hrb⟩) hsame))
      by_contra! h
      exact hnon (fun i => by
        obtain ⟨y, _, hy, he⟩ := h i
        exact ⟨⟨y, hy⟩, he.symm⟩)
    · obtain ⟨y, hxy, hy⟩ := hclose x hxr
      have hyS : y.val ∉ S := fun h => hy.not_ge (hordered y x h hxS)
      have hstrict : coloredNeighbors G S x.val ⊂ G.neighborSet x.val :=
        ssubset_of_subset_not_subset (fun _ h => h.2)
          (fun h => hyS (h hxy).1)
      obtain ⟨i, hi⟩ := exists_palette_outside c ((ncard_lt_ncard hstrict
        (Set.toFinite _)).trans_eq (hdegree x.val))
      exact ⟨i, fun y hy hy' => hi y ⟨hy, hy'⟩⟩
  obtain ⟨i, hi⟩ := hex
  have hnew : Good (insert x.val S) := by
    refine ⟨Or.inr ha, Or.inr hb, ?_, Function.update c x.val i, properOn_update hc hxS hi, ?_⟩
    · rintro v w (hvv | hv) hw
      · have he : v = x := Subtype.ext hvv
        exact he.symm ▸ horder' w (fun h => hw (Or.inr h))
      · exact hordered v w hv (fun h => hw (Or.inr h))
    · have hax : a ≠ x.val := fun he => hxS (he ▸ ha)
      have hbx : b ≠ x.val := fun he => hxS (he ▸ hb)
      simpa [Function.update_of_ne hax, Function.update_of_ne hbx] using hsame
  have hlt : S.ncard < (insert x.val S).ncard :=
    ncard_lt_ncard (ssubset_insert hxS) (Set.toFinite _)
  exact hlt.not_ge (hSmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩))

/-- A finite regular vertex-critical graph whose regular degree is at least three is complete. -/
private theorem regular_critical_complete {X : Type u} [Finite X]
    {G : SimpleGraph X} {k : ℕ} (hk : 3 ≤ k)
    (hdegree : ∀ x, (G.neighborSet x).ncard = k)
    (hbad : ¬ ColorableOn G univ k)
    (hcrit : ∀ T : Set X, T ≠ univ → ColorableOn G T k) :
    ∀ ⦃a b : X⦄, a ≠ b → G.Adj a b := by
  have hpre : (G.induce (∅ : Set X)ᶜ).Preconnected := by
    apply induce_preconnected_of_no_separator
    intro L R hun hin hL hR hcross
    obtain ⟨c, hc⟩ := hcrit L hL
    obtain ⟨d, hd⟩ := hcrit R hR
    apply hbad
    rw [← hun]
    exact ⟨_, properOn_merge hc hd hcross (fun x hx =>
      False.elim (show x ∈ (∅ : Set X) from hin ▸ hx))⟩
  rw [Set.compl_empty] at hpre
  have hpreG : G.Preconnected := by
    intro x y
    exact (hpre ⟨x, mem_univ _⟩ ⟨y, mem_univ _⟩).map G.induceUnivIso.toHom
  intro x y hxy
  by_contra hnxy
  have hr := hpreG x y
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨a, r, b, hra, hrb, hab', hab⟩ :=
    p.exists_adj_adj_not_adj_ne hp (hr.one_lt_dist_of_ne_of_not_adj hxy hnxy)
  have hAB : (G.induce ({a, b} : Set X)ᶜ).Preconnected := by
    apply induce_preconnected_of_no_separator
    exact fun L R hun hin hL hR hcross => no_pair_separator hk hdegree hbad hcrit
      hab hun hin hL hR hcross
  exact hbad (colorable_of_pair (by omega) hdegree hab hab' hra.symm hrb hAB)


private def outNeighbors {X : Type u} (D : Digraph X) (x : X) : Set X :=
  {y | D.Arc x y}

private def inNeighbors {X : Type u} (D : Digraph X) (x : X) : Set X :=
  {y | D.Arc y x}

private theorem outNeighbors_ncard_le {X : Type u} {D : Digraph X} {n : ℕ}
    (hd : D.OutdegreeLE n) (x : X) : (outNeighbors D x).ncard ≤ n :=
  (encard_le_coe_iff_finite_ncard_le.mp (hd x)).2

private theorem outdegreeLE_induce {X : Type u} {D : Digraph X} {n : ℕ}
    (hd : D.OutdegreeLE n) (S : Set X) : (D.induce S).OutdegreeLE n := by
  intro x
  exact (encard_le_encard_of_injOn (f := Subtype.val) (fun _ h => h)
    Subtype.val_injective.injOn).trans (hd x.val)

private theorem sum_out_eq_sum_in {X : Type u} [Fintype X] (D : Digraph X) :
    ∑ x, (outNeighbors D x).ncard = ∑ x, (inNeighbors D x).ncard := by
  classical
  let flip : (Σ x : X, outNeighbors D x) ≃ (Σ x : X, inNeighbors D x) :=
    ⟨fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩, fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  simpa only [Fintype.card_sigma, Set.fintypeCard_eq_ncard] using Fintype.card_congr flip

private theorem critical_degree_eq {X : Type u} [Finite X] {G : SimpleGraph X}
    {k : ℕ} (hbad : ¬ ColorableOn G univ k)
    (hcrit : ∀ S : Set X, S ≠ univ → ColorableOn G S k) :
    ∀ x, k ≤ (G.neighborSet x).ncard := by
  intro x
  by_contra! hx
  let T : Set X := {x}ᶜ
  obtain ⟨c, hc⟩ := hcrit T (fun h => (show x ∉ T by simp [T]) (h.symm ▸ mem_univ x))
  obtain ⟨i, hi⟩ := exists_palette_outside c hx
  have hp := properOn_update hc (show x ∉ T by simp [T]) (fun y _ => hi y)
  have ht : insert x T = univ := by ext y; by_cases h : y = x <;> simp [T, h]
  exact hbad ⟨_, ht ▸ hp⟩

private theorem critical_out_and_total_degrees {X : Type u} [Finite X]
    {D : Digraph X} {n : ℕ} (hOut : D.OutdegreeLE n)
    (hbad : ¬ ColorableOn D.simpleGraph univ (2 * n))
    (hcrit : ∀ S : Set X, S ≠ univ → ColorableOn D.simpleGraph S (2 * n)) :
    (∀ x, (D.simpleGraph.neighborSet x).ncard = 2 * n) ∧
      ∀ x, (outNeighbors D x).ncard = n := by
  classical
  letI := Fintype.ofFinite X
  let out (x : X) := (outNeighbors D x).ncard
  let in' (x : X) := (inNeighbors D x).ncard
  let deg (x : X) := (D.simpleGraph.neighborSet x).ncard
  have hlo (x : X) : 2 * n ≤ deg x := critical_degree_eq hbad hcrit x
  have hsumLo : (∑ _x : X, 2 * n) ≤ ∑ x, deg x := Finset.sum_le_sum (fun x _ => hlo x)
  have hOutN (x : X) : out x ≤ n := outNeighbors_ncard_le hOut x
  have hsumOut : (∑ x, out x) ≤ ∑ _x : X, n := Finset.sum_le_sum (fun x _ => hOutN x)
  have hsum : (∑ x, deg x) ≤ 2 * ∑ x, out x := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (x : X) _ =>
      ncard_union_le (outNeighbors D x) (inNeighbors D x))
    change (∑ x, deg x) ≤ (∑ x, (out x + in' x)) at h
    have hbal : (∑ x, out x) = ∑ x, in' x := sum_out_eq_sum_in D
    rw [Finset.sum_add_distrib, ← hbal] at h
    omega
  have hscale : (∑ _x : X, 2 * n) = 2 * ∑ _x : X, n := by
    rw [Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · intro x
    change deg x = 2 * n
    by_contra h
    have hlt : 2 * n < deg x := (hlo x).lt_of_ne (Ne.symm h)
    have h' : (∑ _x : X, 2 * n) < ∑ x, deg x :=
      Finset.sum_lt_sum (fun x _ => hlo x) ⟨x, Finset.mem_univ x, hlt⟩
    omega
  · intro x
    change out x = n
    by_contra h
    have h' : (∑ x, out x) < ∑ _x : X, n :=
      Finset.sum_lt_sum (fun x _ => hOutN x) ⟨x, Finset.mem_univ x, (hOutN x).lt_of_ne h⟩
    omega

private theorem find_critical_induce {X : Type u} [Finite X] {D : Digraph X}
    {n : ℕ} (hn : 0 < n) (hbad : ¬ ColorableOn D.simpleGraph univ (2 * n)) :
    ∃ S : Set X, ¬ ColorableOn (D.induce S).simpleGraph univ (2 * n) ∧
      ∀ T : Set S, T ≠ univ → ColorableOn (D.induce S).simpleGraph T (2 * n) := by
  classical
  let P (m : ℕ) := ∃ S : Set X, S.ncard = m ∧ ¬ ColorableOn D.simpleGraph S (2 * n)
  have hex : ∃ m, P m := ⟨_, univ, rfl, hbad⟩
  obtain ⟨S, hScard, hSbad⟩ := Nat.find_spec hex
  refine ⟨S, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    apply hSbad
    refine ⟨fun x => if hx : x ∈ S then c ⟨x, hx⟩ else ⟨0, by omega⟩, ?_⟩
    intro x y hx hy hxy
    simpa [dif_pos hx, dif_pos hy] using hc (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (mem_univ _) (mem_univ _) hxy
  · intro T hT
    let U : Set X := Subtype.val '' T
    have hUs : U ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hUs' : ¬ S ⊆ U := by
      intro hsu
      apply hT
      rw [eq_univ_iff_forall]
      intro x
      obtain ⟨y, hy, he⟩ := hsu x.property
      exact (Subtype.ext he : y = x) ▸ hy
    have hcard : U.ncard < Nat.find hex := hScard ▸
      ncard_lt_ncard (ssubset_of_subset_not_subset hUs hUs') (Set.toFinite _)
    by_contra hb
    apply (Nat.find_min hex hcard)
    refine ⟨U, rfl, ?_⟩
    rintro ⟨c, hc⟩
    apply hb
    exact ⟨c ∘ Subtype.val, fun x y hx hy hxy =>
      hc (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hxy⟩

private theorem no_arc_leaves_critical {X : Type u} [Finite X] {D : Digraph X}
    {n : ℕ} (hOut : D.OutdegreeLE n) {S : Set X}
    (hSat : ∀ x : S, (outNeighbors (D.induce S) x).ncard = n) :
    ∀ x ∈ S, ∀ y, D.Arc x y → y ∈ S := by
  intro x hx y hxy
  by_contra hy
  let L := Subtype.val '' outNeighbors (D.induce S) ⟨x, hx⟩
  have hL : L.ncard = n := by
    rw [ncard_image_of_injective _ Subtype.val_injective, hSat]
  have hL' : L ⊂ outNeighbors D x := by
    refine ssubset_of_subset_not_subset ?_ (fun hs => ?_)
    · rintro _ ⟨w, hw, rfl⟩
      exact hw
    · obtain ⟨w, _, rfl⟩ := hs hxy
      exact hy w.property
  have h := ncard_lt_ncard hL' (Set.toFinite _)
  exact (hL ▸ h).not_ge (outNeighbors_ncard_le hOut x)


private theorem exists_small_dominating_of_complete {X : Type u} [Finite X] [Nonempty X]
    {D : Digraph X} {n : ℕ} (hn : 2 ≤ n)
    (hfull : ∀ ⦃x y : X⦄, x ≠ y → D.Adj x y)
    (hout : ∀ x, (outNeighbors D x).ncard = n) :
    ∃ A : Set X, A.ncard = n ∧ ∀ x, D.ReachesWithin x A 1 := by
  classical
  let r := Classical.choice ‹Nonempty X›
  let O := outNeighbors D r
  have hO : O.ncard = n := hout r
  have h2 : 1 < O.ncard := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_ncard (Set.toFinite O)).mp h2
  obtain ⟨a, ha, b, hb, hab, harc⟩ :
      ∃ a ∈ O, ∃ b ∈ O, a ≠ b ∧ D.Arc a b := by
    rcases hfull hxy with h | h
    · exact ⟨x, hx, y, hy, hxy, h⟩
    · exact ⟨y, hy, x, hx, hxy.symm, h⟩
  let A := insert r (O \ {a})
  have hrO : r ∉ O := D.loopless r
  have hsize : A.ncard = n := by
    rw [ncard_insert_of_notMem (fun h => hrO h.1) (Set.toFinite _),
      ncard_diff_singleton_of_mem ha, hO]
    omega
  refine ⟨A, hsize, fun z => ?_⟩
  by_cases hzA : z ∈ A
  · exact D.reachesWithin_self hzA 1
  by_cases hzO : z ∈ O
  · have he : z = a := by
      by_contra h
      exact hzA (Or.inr ⟨hzO, h⟩)
    subst z
    exact D.reachesWithin_next harc (Or.inr ⟨hb, hab.symm⟩)
  · have hzr : z ≠ r := fun h => hzA (Or.inl h)
    exact D.reachesWithin_next ((hfull hzr).resolve_right hzO) (Or.inl rfl)

private theorem extend_from_closed_dominators {X : Type u} {D : Digraph X} {n : ℕ}
    {S A : Set X} (hAS : A ⊆ S)
    (hclosed : ∀ x ∈ S, ∀ y, D.Arc x y → y ∈ S)
    (hAdom : ∀ x ∈ S, D.ReachesWithin x A 1)
    (cA : A → Fin n) (hcA : ∀ x y : A, D.Arc x.val y.val → cA x ≠ cA y)
    {R : Set X} (hRdef : R = (S ∪ D.kernelPred A)ᶜ)
    {L : Set R} (cL : L → Fin n)
    (hcL : ∀ x y : L, (D.induce R).Arc x.val y.val → cL x ≠ cL y)
    (hLdom : ∀ x : R, (D.induce R).ReachesWithin x L 1) :
    ∃ (M : Set X) (c : M → Fin n),
      (∀ x y : M, D.Arc x.val y.val → c x ≠ c y) ∧
      ∀ x, D.ReachesWithin x M 1 := by
  classical
  subst R
  let T : Set X := (S ∪ D.kernelPred A)ᶜ
  let B : Set X := Subtype.val '' L
  let M := A ∪ B
  have hBR : B ⊆ (S ∪ D.kernelPred A)ᶜ := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hBack (x : X) (hx : x ∈ B) : (⟨x, hBR hx⟩ : T) ∈ L := by
    obtain ⟨y, hy, he⟩ := (show x ∈ B from hx)
    exact (Subtype.ext he : y = ⟨x, hBR hx⟩) ▸ hy
  let c (x : M) : Fin n := if hx : x.val ∈ A then cA ⟨x.val, hx⟩ else
    cL ⟨⟨x.val, hBR (x.property.resolve_left hx)⟩, hBack x.val (x.property.resolve_left hx)⟩
  refine ⟨M, c, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.val ∈ A <;> by_cases hy : y.val ∈ A
    · simpa only [c, dif_pos hx, dif_pos hy] using hcA ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy
    · exact (hBR (y.property.resolve_left hy) (Or.inl (hclosed _ (hAS hx) _ hxy))).elim
    · exact (hBR (x.property.resolve_left hx) (Or.inr ⟨y.val, hy, hxy⟩)).elim
    · have hx' := x.property.resolve_left hx
      have hy' := y.property.resolve_left hy
      simpa only [c, dif_neg hx, dif_neg hy] using
        hcL ⟨⟨x.val, hBR hx'⟩, hBack x.val hx'⟩ ⟨⟨y.val, hBR hy'⟩, hBack y.val hy'⟩ hxy
  · intro x
    rcases em (x ∈ S ∪ D.kernelPred A) with hx | hx
    · rcases hx with hx | hx
      · exact D.reachesWithin_mono Set.subset_union_left le_rfl (hAdom x hx)
      · exact D.reachesWithin_mono Set.subset_union_left le_rfl
          (D.reachesWithin_one_iff.mpr (Or.inr hx))
    · exact D.reachesWithin_mono Set.subset_union_right le_rfl
        (D.reachesWithin_induce_image (hLdom ⟨x, hx⟩))

/-- For out-degree at most n ≥ 2, a finite digraph has an n-partite dominating set. -/
theorem finitePartiteDominatingSet {X : Type u} [Finite X]
    (D : Digraph X) (n : ℕ) (hn : 2 ≤ n) (hOutdegree : D.OutdegreeLE n) :
    ∃ (A : Set X) (c : A → Fin n),
      (∀ x y : A, D.Arc x.val y.val → c x ≠ c y) ∧
      ∀ x, D.ReachesWithin x A 1 := by
  classical
  suffices aux : ∀ m : ℕ, ∀ {Y : Type u} [Finite Y] (G : Digraph Y), Nat.card Y = m →
      G.OutdegreeLE n → ∃ (A : Set Y) (c : A → Fin n),
      (∀ x y : A, G.Arc x.val y.val → c x ≠ c y) ∧
      ∀ x, G.ReachesWithin x A 1 by
    exact aux _ D rfl hOutdegree
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Y _ G hcard hOut
    by_cases hc : ColorableOn G.simpleGraph univ (2 * n)
    · obtain ⟨c, hc⟩ := hc
      obtain ⟨f, hf⟩ := G.exists_evenClosedWalk_partition_of_coloring c
        (fun _ _ hxy => hc (mem_univ _) (mem_univ _) (Or.inl hxy))
      exact G.exists_partite_dominating_of_evenClosedWalk_partition f hf
    · obtain ⟨S, hSbad, hScrit⟩ := find_critical_induce (by omega) hc
      let H := G.induce S
      have hSnon : Nonempty S := by
        by_contra! hempty
        exact hSbad ⟨fun _ => ⟨0, by omega⟩,
          fun x _ _ _ _ => isEmptyElim x⟩
      obtain ⟨hdegree, hSat⟩ := critical_out_and_total_degrees
        (outdegreeLE_induce hOut S) hSbad hScrit
      have hfull : ∀ ⦃x y : S⦄, x ≠ y → H.Adj x y :=
        regular_critical_complete (by omega) hdegree hSbad hScrit
      have hclosed := no_arc_leaves_critical hOut hSat
      obtain ⟨A', hAcard, hA'dom⟩ := exists_small_dominating_of_complete hn hfull hSat
      let A : Set Y := Subtype.val '' A'
      have hAS : A ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.property
      have hAdom : ∀ x ∈ S, G.ReachesWithin x A 1 := fun x hx =>
        G.reachesWithin_induce_image (hA'dom ⟨x, hx⟩)
      letI := Fintype.ofFinite A
      let e : A ≃ Fin n := Fintype.equivFinOfCardEq (by
        rw [Set.fintypeCard_eq_ncard, ncard_image_of_injective _ Subtype.val_injective, hAcard])
      let R : Set Y := (S ∪ G.kernelPred A)ᶜ
      have hRlt : Nat.card R < m := by
        rw [← hcard, Nat.card_coe_set_eq]
        refine ncard_lt_card (fun he => ?_)
        obtain ⟨x⟩ := hSnon
        have hr : x.val ∈ R := he.symm ▸ mem_univ _
        exact hr (Or.inl x.property)
      obtain ⟨L, cL, hcL, hLdom⟩ := ih _ hRlt (G.induce R) rfl (outdegreeLE_induce hOut R)
      exact extend_from_closed_dominators hAS hclosed hAdom e
        (fun x y hxy he => G.loopless y.val (congrArg Subtype.val (e.injective he) ▸ hxy))
        rfl cL hcL hLdom

end BorelGraphMission
