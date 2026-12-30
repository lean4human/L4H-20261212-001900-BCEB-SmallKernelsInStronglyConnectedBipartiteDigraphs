import Target
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- The cycles and four-vertex tail come from Penev, Stein and Trujillo-Negrete,
-- arXiv:2608.00825v1, Section 4. The arc from the last tail vertex to A₁ and
-- the bridges from the third tail vertex make the family strongly connected.
private def moduleSuccessors (a : Fin 25) : List (Fin 25) :=
  if a.val < 10 then
    [Fin.ofNat 25 ((a.val + 1) % 10)] ++
      (if a.val % 2 = 1 then [10] else [])
  else if a.val < 20 then
    [Fin.ofNat 25 (10 + (a.val - 10 + 1) % 10)] ++
      (if a = 10 then [20] else [])
  else if a = 20 then [21]
  else if a = 21 then [22]
  else if a = 22 then [23, 10]
  else if a = 23 then [1]
  else []

-- The extra vertex represents all other modules. Entry is through B₀
-- and exit is from the third vertex of the return path.
private def successors (outside : Bool) (a : Fin 25) : List (Fin 25) :=
  moduleSuccessors a ++
    (if outside then
      if a = 22 then [24] else if a = 24 then [10, 24] else []
    else [])

private def within (outside : Bool) (a : Fin 25) : ℕ → List (Fin 25)
  | 0 => [a]
  | n + 1 =>
      let previous := within outside a n
      (previous ++ previous.flatMap (successors outside)).eraseDups

private theorem within_step {outside : Bool} {n : ℕ} {a b c : Fin 25}
    (hb : b ∈ within outside a n) (hc : c ∈ successors outside b) :
    c ∈ within outside a (n + 1) := by
  rw [within, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨b, hb, hc⟩

private theorem within_mono (outside : Bool) (a : Fin 25) :
    ∀ {m n}, m ≤ n → ∀ {b}, b ∈ within outside a m → b ∈ within outside a n := by
  intro m n h
  induction h with
  | refl => exact fun hb => hb
  | step _ ih =>
    intro b hb
    rw [within, List.mem_eraseDups, List.mem_append]
    exact Or.inl (ih hb)

private def widen (a : Fin 24) : Fin 25 := ⟨a.val, a.isLt.trans (by decide)⟩

private def moduleDigraph (r : ℕ) : Digraph (Fin r × Fin 24) where
  Adj a b :=
    (a.1 = b.1 ∧ widen b.2 ∈ moduleSuccessors (widen a.2)) ∨
    (a.2 = 22 ∧ b.2 = 10)

private instance moduleQuiver (r : ℕ) : Quiver.{0} (Fin r × Fin 24) :=
  ⟨fun a b => PLift ((moduleDigraph r).Adj a b)⟩

private def moduleColor (a : Fin 25) : Bool :=
  decide ((a.val + (if 20 ≤ a.val then 1 else 0)) % 2 = 1)

private theorem moduleColor_edge :
    ∀ a b : Fin 25, b ∈ moduleSuccessors a → moduleColor a ≠ moduleColor b := by decide

private theorem color_edge {r : ℕ} {a b : Fin r × Fin 24}
    (h : (moduleDigraph r).Adj a b) : moduleColor (widen a.2) ≠ moduleColor (widen b.2) := by
  rcases h with ⟨_, h⟩ | ⟨ha, hb⟩
  · exact moduleColor_edge _ _ h
  · rw [ha, hb]
    decide

private def project {r : ℕ} (i : Fin r) (a : Fin r × Fin 24) : Fin 25 :=
  if a.1 = i then widen a.2 else 24

private theorem project_edge {r : ℕ} (i : Fin r) {a b : Fin r × Fin 24}
    (h : (moduleDigraph r).Adj a b) : project i b ∈ successors true (project i a) := by
  rcases h with ⟨hab, h⟩ | ⟨ha, hb⟩
  · by_cases hi : b.1 = i
    · have hi' : a.1 = i := hab.trans hi
      simp only [project, hi, hi', ite_true, successors, List.mem_append]
      exact Or.inl h
    · have hi' : a.1 ≠ i := fun hi' => hi (hab.symm.trans hi')
      simpa only [project, hi, hi', ite_false] using
        (show (24 : Fin 25) ∈ successors true 24 by decide)
  · by_cases hi : a.1 = i <;> by_cases hj : b.1 = i <;>
      simp only [project, hi, hj, ha, hb, ite_true, ite_false] <;> decide

private theorem project_path {r : ℕ} (i : Fin r) {a b : Fin r × Fin 24}
    (p : Quiver.Path a b) : project i b ∈ within true (project i a) p.length := by
  induction p with
  | nil => simp [within]
  | cons p e ih => exact within_step ih (project_edge i e.down)

private def collapse (a : Fin 25) : Fin 24 := Fin.ofNat 24 a.val

private theorem widen_collapse {a : Fin 25} (h : a.val < 24) :
    widen (collapse a) = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt h

private theorem local_endpoints :
    ∀ a b : Fin 25, b ∈ successors false a → a.val < 24 ∧ b.val < 24 := by decide

private theorem within_has_path {r : ℕ} (i : Fin r) (a : Fin 25) :
    ∀ n (b : Fin 25), b ∈ within false a n →
      Nonempty (Quiver.Path (i, collapse a) (i, collapse b)) := by
  intro n
  induction n with
  | zero =>
    intro b hb
    obtain rfl : b = a := by simpa [within] using hb
    exact ⟨Quiver.Path.nil⟩
  | succ n ih =>
    intro b hb
    rw [within, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hb
    rcases hb with hb | ⟨c, hc, he⟩
    · exact ih b hb
    · obtain ⟨p⟩ := ih c hc
      have ⟨hc', hb'⟩ := local_endpoints c b he
      have h : (moduleDigraph r).Adj (i, collapse c) (i, collapse b) :=
        Or.inl ⟨rfl, by simpa [successors, widen_collapse hc', widen_collapse hb'] using he⟩
      exact ⟨p.cons (PLift.up h)⟩

private theorem to_exit : ∀ a : Fin 24, (22 : Fin 25) ∈ within false (widen a) 12 := by decide

private theorem from_entry : ∀ b : Fin 24, widen b ∈ within false 10 14 := by decide

private theorem collapse_widen (a : Fin 24) : collapse (widen a) = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

private theorem simple_path {V : Type} [Quiver V] {a b : V}
    (p : Quiver.Path a b) : ∃ s : Quiver.Path a b, s.vertices.Nodup := by
  classical
  induction p with
  | nil => exact ⟨Quiver.Path.nil, by simp⟩
  | @cons b c p e ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases hc : c ∈ s.vertices
    · obtain ⟨u, v, rfl⟩ := s.exists_eq_comp_of_mem_vertices hc
      have hv : c :: v.vertices.tail = v.vertices :=
        (congrArg (fun x => x :: v.vertices.tail) v.vertices_head_eq.symm).trans
          (List.cons_head_tail v.vertices_ne_nil)
      rw [Quiver.Path.vertices_comp, ← hv] at hs
      change (u.vertices.dropLast ++ ([c] ++ v.vertices.tail)).Nodup at hs
      rw [← List.append_assoc, Quiver.Path.dropLast_append_end_eq] at hs
      exact ⟨u, (List.nodup_append.mp hs).1⟩
    · exact ⟨s.cons e, by rw [Quiver.Path.vertices_cons, List.nodup_concat]; exact ⟨hc, hs⟩⟩

private theorem strongly_connected {r : ℕ} (a b : Fin r × Fin 24) :
    ∃ p : Quiver.Path a b, p.vertices.Nodup := by
  have ⟨p⟩ := within_has_path a.1 (widen a.2) 12 22 (to_exit a.2)
  have ⟨s⟩ := within_has_path b.1 10 14 (widen b.2) (from_entry b.2)
  rw [collapse_widen] at p s
  change Quiver.Path (a.1, a.2) (a.1, (22 : Fin 24)) at p
  change Quiver.Path (b.1, (10 : Fin 24)) (b.1, b.2) at s
  have h : (moduleDigraph r).Adj (a.1, 22) (b.1, 10) := Or.inr ⟨rfl, rfl⟩
  exact simple_path ((p.cons (PLift.up h)).comp s)

private def cycleA (a : Fin 25) : Prop := a.val < 10
private def cycleB (a : Fin 25) : Prop := 10 ≤ a.val ∧ a.val < 20
private def tailVertex (a : Fin 25) : Prop := 20 ≤ a.val ∧ a.val < 24
private def farA (a : Fin 25) : Prop := a.val = 0 ∨ 5 ≤ a.val ∧ a.val < 10
private def farB (a : Fin 25) : Prop := 14 ≤ a.val ∧ a.val < 20
private def oddA (a : Fin 25) : Prop := cycleA a ∧ a.val % 2 = 1
private def near (a b : Fin 25) : Prop := b ∈ within true a 4

private instance (a : Fin 25) : Decidable (cycleA a) := inferInstanceAs (Decidable (_ < _))
private instance (a : Fin 25) : Decidable (cycleB a) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a : Fin 25) : Decidable (tailVertex a) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a : Fin 25) : Decidable (farA a) := inferInstanceAs (Decidable (_ ∨ _))
private instance (a : Fin 25) : Decidable (farB a) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a : Fin 25) : Decidable (oddA a) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a b : Fin 25) : Decidable (near a b) :=
  inferInstanceAs (Decidable (b ∈ within true a 4))

-- Certificate for the two far regions and the last vertex of the return path.
private theorem near_farA : ∀ a b : Fin 25, farA b → near a b → cycleA a := by decide
private theorem near_farB : ∀ a b : Fin 25, farB b → near a b → cycleB a := by decide
private theorem misses_farA :
    ∀ a : Fin 25, cycleA a → ∃ b : Fin 25, farA b ∧ ¬ near a b := by decide
private theorem misses_farB :
    ∀ a : Fin 25, cycleB a → ∃ b : Fin 25, farB b ∧ ¬ near a b := by decide
private theorem near_last : ∀ a : Fin 25, near a 23 → a = 10 ∨ tailVertex a := by decide

-- When B₀ is selected, independence forbids odd A vertices. If no return
-- vertex is selected, each odd A target must be reached by an even A center.
private theorem near_oddA :
    ∀ a b : Fin 25, oddA b → near a b → cycleA a ∨ tailVertex a := by decide
private theorem oddA_edge : ∀ a : Fin 25, oddA a → (10 : Fin 25) ∈ moduleSuccessors a := by decide
private theorem misses_odd_pair :
    ∀ a b : Fin 25, cycleA a → ¬ oddA a → cycleA b → ¬ oddA b →
      ∃ c : Fin 25, oddA c ∧ ¬ near a c ∧ ¬ near b c := by decide

private theorem two_centers {S : Finset (Fin 25)} {region far : Fin 25 → Prop}
    (cover : ∀ b, far b → ∃ a ∈ insert 24 S, near a b)
    (home : ∀ a b, far b → near a b → region a)
    (localRegion : ¬ region 24)
    (nonemptyFar : ∃ b, far b)
    (miss : ∀ a, region a → ∃ b, far b ∧ ¬ near a b) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ region a ∧ region b ∧ a ≠ b := by
  obtain ⟨v, hv⟩ := nonemptyFar
  obtain ⟨a, ha, hna⟩ := cover v hv
  have har := home a v hv hna
  obtain ⟨w, hw, hmw⟩ := miss a har
  obtain ⟨b, hb, hnb⟩ := cover w hw
  have hbr := home b w hw hnb
  have mem (z : Fin 25) (hz : z ∈ insert 24 S) (hr : region z) : z ∈ S := by
    rcases Finset.mem_insert.mp hz with rfl | hm
    · exact (localRegion hr).elim
    · exact hm
  exact ⟨a, b, mem a ha har, mem b hb hbr, har, hbr, fun he => hmw (he.symm ▸ hnb)⟩

private theorem five_of_distinct {S : Finset (Fin 25)} {a b c d e : Fin 25}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : 5 ≤ S.card := by
  have hsub : ({a, b, c, d, e} : Finset (Fin 25)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [ha, hb, hc, hd, he]
  have h := Finset.card_le_card hsub
  simpa [Finset.card_insert_of_notMem, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde] using h

private theorem five_centers (S : Finset (Fin 25))
    (cover : ∀ b : Fin 25, b.val < 24 → ∃ a ∈ insert 24 S, near a b)
    (independent : ∀ a b, a ∈ S → b ∈ S → b ∉ moduleSuccessors a) :
    5 ≤ S.card := by
  classical
  obtain ⟨a₁, a₂, ha₁, ha₂, hA₁, hA₂, hneA⟩ :=
    two_centers (fun b hb => cover b (by rcases hb with h | ⟨_, h⟩ <;> omega))
      near_farA (by decide) ⟨0, by decide⟩ misses_farA
  obtain ⟨b₁, b₂, hb₁, hb₂, hB₁, hB₂, hneB⟩ :=
    two_centers (fun b hb => cover b (by have := hb.2; omega))
      near_farB (by decide) ⟨14, by decide⟩ misses_farB
  have disAB {a b : Fin 25} (ha : cycleA a) (hb : cycleB b) : a ≠ b := by
    rintro rfl
    exact (Nat.not_lt_of_ge hb.1 ha)
  by_cases ht : ∃ t ∈ S, tailVertex t
  · obtain ⟨t, ht, htT⟩ := ht
    have disAT {a : Fin 25} (ha : cycleA a) : a ≠ t := by
      rintro rfl
      exact Nat.not_lt_of_ge (Nat.le_trans (by decide : 10 ≤ 20) htT.1) ha
    have disBT {b : Fin 25} (hb : cycleB b) : b ≠ t := by
      rintro rfl
      exact Nat.not_lt_of_ge htT.1 hb.2
    exact five_of_distinct ha₁ ha₂ hb₁ hb₂ ht hneA (disAB hA₁ hB₁) (disAB hA₁ hB₂)
      (disAT hA₁) (disAB hA₂ hB₁) (disAB hA₂ hB₂) (disAT hA₂) hneB
      (disBT hB₁) (disBT hB₂)
  · obtain ⟨t, htM, htN⟩ := cover 23 (by decide)
    have hb₀ : (10 : Fin 25) ∈ S := by
      rcases near_last t htN with rfl | htT
      · simpa using htM
      rcases Finset.mem_insert.mp htM with rfl | hm
      · exact ((show ¬ tailVertex 24 by decide) htT).elim
      · exact (ht ⟨t, hm, htT⟩).elim
    have even {a : Fin 25} (ha : a ∈ S) : ¬ oddA a :=
      fun ho => independent a 10 ha hb₀ (oddA_edge a ho)
    obtain ⟨w, hw, hm₁, hm₂⟩ := misses_odd_pair a₁ a₂ hA₁ (even ha₁) hA₂ (even ha₂)
    obtain ⟨a₃, ha₃, hn₃⟩ := cover w (by have h := hw.1; change w.val < 10 at h; omega)
    have hA₃ : cycleA a₃ := by
      rcases near_oddA a₃ w hw hn₃ with ha | htT
      · exact ha
      rcases Finset.mem_insert.mp ha₃ with rfl | hm
      · exact ((show ¬ tailVertex 24 by decide) htT).elim
      · exact (ht ⟨a₃, hm, htT⟩).elim
    have ha₃' : a₃ ∈ S := by
      rcases Finset.mem_insert.mp ha₃ with rfl | h
      · exact ((show ¬ cycleA 24 by decide) hA₃).elim
      · exact h
    exact five_of_distinct ha₁ ha₂ ha₃' hb₁ hb₂ hneA (fun h => hm₁ (h.symm ▸ hn₃))
      (disAB hA₁ hB₁) (disAB hA₁ hB₂) (fun h => hm₂ (h.symm ▸ hn₃))
      (disAB hA₂ hB₁) (disAB hA₂ hB₂) (disAB hA₃ hB₁) (disAB hA₃ hB₂) hneB

private theorem module_bound {r : ℕ} (Q : Finset (Fin r × Fin 24))
    (independent : ∀ a b, a ∈ Q → b ∈ Q → ¬ (moduleDigraph r).Adj a b)
    (cover : ∀ v, ∃ a ∈ Q, ∃ p : Quiver.Path a v, p.length ≤ 4)
    (i : Fin r) : 5 ≤ (Q.filter (fun a => a.1 = i)).card := by
  let S := (Q.filter (fun a => a.1 = i)).image (fun a => widen a.2)
  refine (five_centers S ?_ ?_).trans Finset.card_image_le
  · intro b hb
    obtain ⟨a, ha, p, hp⟩ := cover (i, ⟨b.val, hb⟩)
    have hpb : project i (i, (⟨b.val, hb⟩ : Fin 24)) = b := by
      simpa [project] using (Fin.ext (rfl : b.val = b.val) : widen ⟨b.val, hb⟩ = b)
    refine ⟨project i a, ?_, ?_⟩
    · by_cases hi : a.1 = i
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hi⟩, by simp [project, hi]⟩
      · simp [project, hi]
    · rw [← hpb]
      exact within_mono _ _ hp (project_path i p)
  · intro a b ha hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hx, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyi⟩ := Finset.mem_filter.mp hy
    exact independent x y hx hy (Or.inl ⟨hxi.trans hyi.symm, hab⟩)

private theorem size_bound {r : ℕ} (Q : Finset (Fin r × Fin 24))
    (independent : ∀ a b, a ∈ Q → b ∈ Q → ¬ (moduleDigraph r).Adj a b)
    (cover : ∀ v, ∃ a ∈ Q, ∃ p : Quiver.Path a v, p.length ≤ 4) :
    r * 5 ≤ Q.card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := (Finset.univ : Finset (Fin r))) (fun _ _ => Finset.mem_univ _)]
  simpa using Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) =>
    module_bound Q independent cover i

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨C, hC⟩ := h 4 (by decide)
  let r := 5 * C + 1
  obtain ⟨Q, hi, hc, hQ⟩ := hC (Fin r × Fin 24) (moduleDigraph r)
    (fun a ha => color_edge ha rfl)
    ⟨fun a => moduleColor (widen a.2), fun _ _ => color_edge⟩
    strongly_connected
  have hl := size_bound Q hi fun v => by
    obtain ⟨a, ha, p, _, hp⟩ := hc v
    exact ⟨a, ha, p, hp⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hQ
  dsimp [r] at hl hQ
  omega
