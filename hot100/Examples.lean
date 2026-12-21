import CodewithProve.Hot100
namespace Hot100
open Tree Py Jumps Floyd Slide

namespace P1
#guard (fast (fun i => [2,7,11,15].getD i 0) 4 9).1 == some (0,1)
end P1

namespace P2
#guard (fast [9,9,9] [1]).1 == [0,0,0,1]
end P2

namespace P3
#guard (sweep "abba".toList).best == 2
end P3

namespace P4
#guard (fast (fun _ => 2) (fun i => if i = 0 then 1 else 3) 1 2).1 == 4
end P4

namespace P5
#guard (fast "cbbd".toList).word == "bb".toList
end P5

namespace P11
#guard (fast (fun i => #[1,8,6,2,5,4,8,3,7][i]?.getD 0) 9).1 == 49
end P11

namespace P15
#guard (ThreeSum.run #[-1,0,1,2,-1,-4]).length == 2
end P15

namespace P17
#guard (fast [2,3]).1.length == 9
end P17

namespace P19
#guard (P19.fast [1,2,3] 3).1 == [2,3]
end P19

namespace P20
#guard answer "{[()]}".toList && !(answer "([)]".toList)
end P20

namespace P21
#guard (fast [1,2,4] [1,3,4]).1 == [1,1,2,3,4,4]
end P21

namespace P22
#guard (fast 3).length == 5
end P22

namespace P23
#guard (combine [[1,4,9],[],[3,5],[2],[0]]).1 == [0,1,2,3,4,5,9]
end P23

namespace P24
#guard (P24.fast [1,2,3]).1 == [2,1,3]
end P24

namespace P25
#guard (P25.fast [1,2,3,4,5] 3).1 == [3,2,1,4,5]
end P25

namespace P31
#guard (fast [1,5,1]).1 == [5,1,1]
#guard (fast [3,2,1]).1 == [1,2,3]
end P31

namespace P32
#guard (linear ")()())".toList).2.1 == 4
#guard (linear "()(())".toList).2.1 == 6
end P32

namespace P33
#guard (fast (fun i => #[4,5,6,7,0,1,2][i]?.getD 0) 7 0).1 == 4
end P33

namespace P34
#guard (fast (fun i => #[1,2,2,2,3][i]?.getD 0) 5 2).1 == (1,3)
#guard (fast (fun _ => 0) 0 1).1 == (-1,-1)
end P34

namespace P35
#guard (fast (fun i => #[1,3,5,6][i]?.getD 0) 4 2).1 == 1
end P35

namespace P39
#guard (fast [2,3,6,7] 7).length == 2
end P39

namespace P41
#guard (fast [3,4,-1,1]).1 == 2
end P41

namespace P42
#guard (fast [0,1,0,2,1,0,1,3,2,1,2,1]).1 == 6
end P42

namespace P45
#guard (solve (fun i => #[2,3,1,1,4][i]?.getD 0) 4).1 == some 2
end P45

namespace P46
#guard (enumerate [1,2,3,4]).1.length == 24
end P46

namespace P48
#guard (fast (fun i j => Int.ofNat (2*i+j+1)) 2).1 == [[3,1],[4,2]]
end P48

namespace P49
#guard (fast ["abc".toList,"foo".toList,"bac".toList]).1.length == 2
end P49

namespace P51
#guard (fast 4).1.length == 2
end P51

namespace P53
#guard (code53.run (-3) [-4,-1,-5]).1 == -1
end P53

namespace P54
#guard (fast (fun i j => (3*i+j+1 : Nat)) 3 3).1 == [1,2,3,6,9,8,7,4,5]
end P54

namespace P55
#guard (P55.fast (fun i => #[3,2,1,0,4][i]?.getD 0) 4).1 == false
end P55

namespace P56
#guard (fast [(1,3),(8,10),(2,6)]).1 == [(1,6),(8,10)]
end P56

namespace P62
#guard (fast 2 6).1 == 28
end P62

namespace P64
#guard (fast (fun i j => if i = j then 1 else 3) 1 1).1 == 5
end P64

namespace P70
#guard (code70.run 0 (List.replicate 5 0)).1 == 8
end P70

namespace P72
#guard (fast "horse".toList.toArray "ros".toList.toArray).1 == 3
end P72

namespace P73
#guard (fast (fun i j => if i+j = 0 then 0 else 1) 2 2).1 == [[0,0],[0,1]]
end P73

namespace P74
#guard (fast (fun i j => Int.ofNat (3*i+j)) 4 3 8).1
end P74

namespace P75
#guard (P75.fast [2,0,1,0]).1 == [0,0,1,2]
end P75

namespace P76
#guard (find "ABC".toList "ADOBECODEBANC".toList "ABC".toList).1 == "BANC".toList
end P76

namespace P78
#guard (fast [1,2,3]).1.length == 8
end P78

namespace P79
#guard fast (fun i => "ABCD".toList.getD i ' ') 2 2 "ABD".toList
#guard !fast (fun i => "ABCD".toList.getD i ' ') 2 2 "ABA".toList
end P79

namespace P84
#guard (fast [2,1,5,6,2,3]).1 == 10
end P84

namespace P94
#guard (P94.fast sample).1 == [1,2,3]
end P94

namespace P98
#guard (P98.fast sample).1 && !(P98.fast (mirror sample)).1
end P98

namespace P101
#guard !(P101.fast sample).1
end P101

namespace P102
#guard (P102.fast sample).1 == [[2],[1,3]]
end P102

namespace P104
#guard (run sample).1 == 2
end P104

namespace P105
#guard (fast [2,1,3] [1,2,3]).1 == sample
end P105

namespace P108
#guard (fast [1,2,3]).1 == sample
end P108

namespace P114
#guard (P114.fast sample).1 == rightList [2,1,3]
end P114

namespace P118
#guard (fast 4).1 == [[1],[1,1],[1,2,1],[1,3,3,1]]
end P118

namespace P121
#guard (code121.run 7 [7,1,5,3,6,4]).1 == 5
end P121

namespace P124
#guard (fast sample).best == some 6
#guard (fast (leaf (-8))).best == some (-8)
end P124

namespace P128
#guard (fast [100,4,200,1,3,2,2]).1 == 4
end P128

namespace P131
#guard (fast "aab".toList).1.length == 2
end P131

namespace P136
#guard (code136.run 0 [2,-9,2]).1 == -9
end P136

namespace P138
#guard (run [(5,some 1),(4,none)] 3).1 == [(5,some 4),(4,none)]
end P138

namespace P139
#guard (fast "leetcode".toList.toArray ["leet".toList,"code".toList]).1
end P139

namespace P141
#guard (fast ⟨1,fun x => #[0,2,3,4,2][x]?.getD 0⟩ 5).1
end P141

namespace P142
#guard (detect ⟨1,fun x => #[0,2,3,4,2][x]?.getD 0⟩ 5).1 == 2
#guard (detect ⟨1,fun x => #[0,2,3,0][x]?.getD 0⟩ 4).1 == 0
end P142

namespace P146
#guard (online 2 [.put 1 3,.put 2 4,.get 1,.put 3 5,.get 2,.get 3]).1 == [3,-1,5]
#guard (online 0 [.put 1 6,.get 1]).1 == [-1]
#guard (fast 1 [.put 1 8,.get 1,.put 2 7,.get 1]).1 == [8,-1]
end P146

namespace P148
#guard (P148.fast [3,2,4,1,-1]).1 == [-1,1,2,3,4]
end P148

namespace P152
#guard (code152.run (-2) [3,-4]).1 == 24
end P152

namespace P153
#guard (fast (fun i => #[3,4,5,1,2][i]?.getD 0) 5).1 == 1
end P153

namespace P155
#guard (online [.push 2,.push 1,.getMin,.pop,.getMin]).1 == [some 1,some 2]
#guard (fast [.push 2,.push 1,.getMin,.pop,.getMin]).1.2 == [some 2,some 1]
end P155

namespace P160
#guard (fast [1,2,8,9] [3,8,9]).1 == some 8
end P160

namespace P169
#guard (code169.run 0 [1,2,1]).1 == 1
end P169

namespace P189
#guard (P189.fast [1,2,3] 4).1 == [3,1,2]
end P189

namespace P198
#guard (code198.run 0 [2,7,9,3,1]).1 == 12
end P198

namespace P199
#guard (P199.fast sample).1 == [2,3]
end P199

namespace P200
#guard (fast (fun i => #[1,1,0,1,0,1][i]?.getD 0) 2 3).1 == 2
end P200

namespace P206
#guard (fast [1,2,3]).1 == [3,2,1]
end P206

namespace P207
#guard (fast (fun x => if x = 0 then [1] else []) 2).1
#guard !(fast (fun x => [1-x]) 2).1
end P207

namespace P208
#guard (online [.insert [1,2],.lookup true [1],.lookup false [1],.insert [1],.lookup true [1]]).1 == [false,true,true]
#guard (ask (wordsTrie [[0,1,2]]).1 false [0,1]).1
#guard !(ask (wordsTrie [[0,1,2]]).1 true [0,1]).1
end P208

namespace P215
#guard (selectK [3,2,1,5,6,4] 2).1 == 5
#guard (selectK [1,9,9,2,3] 2).1 == 9
#guard (fast [3,2,1,5,6,4] 2).1 == 5
end P215

namespace P226
#guard (run sample).1 == node 2 (leaf 3) (leaf 1)
end P226

namespace P230
#guard (P230.fast sample 3).1 == some 3
#guard (seek sample 0).1 == some 1
end P230

namespace P234
#guard (fast [1,2,2,1]).1 && !(fast [1,2]).1
end P234

namespace P236
#guard (run sample 1 3).1 == some 2
end P236

namespace P238
#guard (P238.fast [0,2,3]).1 == [6,0,0]
end P238

namespace P239
#guard (fast [1,3,-1,-3,5,3,6,7] 3).1 == [3,3,5,5,6,7]
end P239

namespace P240
#guard (stair (fun i j => Int.ofNat (i+j)) 3 0 2 3).1
end P240

namespace P279
#guard (fast 12).1 == 3
#guard (fast 13).1 == 2
end P279

namespace P283
#guard (P283.fast [0,2,0,3]).1 == [2,3,0,0]
end P283

namespace P287
#guard (fast (n:=4) (fun i => #[1,3,4,2,2][i.val]?.getD 0)).1 == 2
end P287

namespace P295
#guard (fast [.add 1,.add 2,.median,.add 3,.median]).1 == [3,4]
#guard (fast [.add (-4),.add 3,.add (-4),.median,.add 3,.median]).1 == [-8,-1]
end P295

namespace P300
#guard (fast [10,9,2,5,3,7,101,18]).1 == 4
end P300

namespace P322
#guard (P322.fast [1,2,5] 11).1 == 3
#guard (P322.fast [2] 3).1 == -1
end P322

namespace P347
#guard (buckets [1,2,1,3,1,2] 2).1 == [1,2]
#guard (fast [1,2,1,3,1,2] 2).1 == [1,2]
end P347

namespace P394
#guard (fast "3[a2[c]]".toList).1 == "accaccacc".toList
end P394

namespace P416
#guard (fast 63 [1,5,11,5]).1
end P416

namespace P437
#guard (fast sample 3).1 == 2
#guard (fast (node 0 (leaf 0) (leaf 0)) 0).1 == 5
end P437

namespace P438
#guard (find "abc".toList "cbaebabacd".toList "abc".toList).2.1 == [0,6]
end P438

namespace P543
#guard answer sample == 2
end P543

namespace P560
#guard (fast [1,-1,0] 0).1 == 3
end P560

namespace P739
#guard (fast [73,74,75,71,69,72,76,73]).1 == [1,1,4,2,1,1,0,0]
end P739

namespace P763
#guard (fast "ababcbacadefegdehijhklij".toList).1 == [9,7,8]
end P763

namespace P994
#guard (fast (fun i => #[2,1,1,1,1,0,0,1,1][i]?.getD 0) 3 3).1 == 4
end P994

namespace P1143
#guard (fast "abcde".toList.toArray "ace".toList.toArray).1 == 3
end P1143

end Hot100
