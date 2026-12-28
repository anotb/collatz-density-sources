module
public import D37GrantIndex

public section
namespace CollatzLocal.Frugal.Gain.Books.Account
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

open Archive

theorem part0 : Receipt bank 0 9 8253087275312 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 0 (by decide))
        (one (F:=item1) bank 1 (by decide) rfl checked1))
      (Receipt.join
        (one (F:=item2) bank 2 (by decide) rfl checked2)
        (zero bank 3 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item4) bank 4 (by decide) rfl checked4)
        (one (F:=item5) bank 5 (by decide) rfl checked5))
      (Receipt.join
        (zero bank 6 (by decide))
        (Receipt.join
          (one (F:=item7) bank 7 (by decide) rfl checked7)
          (one (F:=item8) bank 8 (by decide) rfl checked8))))

theorem part1 : Receipt bank 9 9 8707449411904 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 9 (by decide))
        (one (F:=item10) bank 10 (by decide) rfl checked10))
      (Receipt.join
        (one (F:=item11) bank 11 (by decide) rfl checked11)
        (zero bank 12 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item13) bank 13 (by decide) rfl checked13)
        (one (F:=item14) bank 14 (by decide) rfl checked14))
      (Receipt.join
        (zero bank 15 (by decide))
        (Receipt.join
          (one (F:=item16) bank 16 (by decide) rfl checked16)
          (one (F:=item17) bank 17 (by decide) rfl checked17))))

theorem part2 : Receipt bank 18 9 11465984644144 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 18 (by decide))
        (one (F:=item19) bank 19 (by decide) rfl checked19))
      (Receipt.join
        (one (F:=item20) bank 20 (by decide) rfl checked20)
        (zero bank 21 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item22) bank 22 (by decide) rfl checked22)
        (one (F:=item23) bank 23 (by decide) rfl checked23))
      (Receipt.join
        (zero bank 24 (by decide))
        (Receipt.join
          (one (F:=item25) bank 25 (by decide) rfl checked25)
          (one (F:=item26) bank 26 (by decide) rfl checked26))))

theorem part3 : Receipt bank 27 9 8844221062800 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 27 (by decide))
        (one (F:=item28) bank 28 (by decide) rfl checked28))
      (Receipt.join
        (one (F:=item29) bank 29 (by decide) rfl checked29)
        (zero bank 30 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item31) bank 31 (by decide) rfl checked31)
        (one (F:=item32) bank 32 (by decide) rfl checked32))
      (Receipt.join
        (zero bank 33 (by decide))
        (Receipt.join
          (one (F:=item34) bank 34 (by decide) rfl checked34)
          (one (F:=item35) bank 35 (by decide) rfl checked35))))

theorem part4 : Receipt bank 36 9 11880157659632 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 36 (by decide))
        (one (F:=item37) bank 37 (by decide) rfl checked37))
      (Receipt.join
        (one (F:=item38) bank 38 (by decide) rfl checked38)
        (zero bank 39 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item40) bank 40 (by decide) rfl checked40)
        (one (F:=item41) bank 41 (by decide) rfl checked41))
      (Receipt.join
        (zero bank 42 (by decide))
        (Receipt.join
          (one (F:=item43) bank 43 (by decide) rfl checked43)
          (one (F:=item44) bank 44 (by decide) rfl checked44))))

theorem part5 : Receipt bank 45 9 7652710370176 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 45 (by decide))
        (one (F:=item46) bank 46 (by decide) rfl checked46))
      (Receipt.join
        (one (F:=item47) bank 47 (by decide) rfl checked47)
        (zero bank 48 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item49) bank 49 (by decide) rfl checked49)
        (one (F:=item50) bank 50 (by decide) rfl checked50))
      (Receipt.join
        (zero bank 51 (by decide))
        (Receipt.join
          (one (F:=item52) bank 52 (by decide) rfl checked52)
          (one (F:=item53) bank 53 (by decide) rfl checked53))))

theorem part6 : Receipt bank 54 9 9154414812416 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 54 (by decide))
        (one (F:=item55) bank 55 (by decide) rfl checked55))
      (Receipt.join
        (one (F:=item56) bank 56 (by decide) rfl checked56)
        (zero bank 57 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item58) bank 58 (by decide) rfl checked58)
        (one (F:=item59) bank 59 (by decide) rfl checked59))
      (Receipt.join
        (zero bank 60 (by decide))
        (Receipt.join
          (one (F:=item61) bank 61 (by decide) rfl checked61)
          (one (F:=item62) bank 62 (by decide) rfl checked62))))

theorem part7 : Receipt bank 63 9 11702471874832 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 63 (by decide))
        (one (F:=item64) bank 64 (by decide) rfl checked64))
      (Receipt.join
        (one (F:=item65) bank 65 (by decide) rfl checked65)
        (zero bank 66 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item67) bank 67 (by decide) rfl checked67)
        (one (F:=item68) bank 68 (by decide) rfl checked68))
      (Receipt.join
        (zero bank 69 (by decide))
        (Receipt.join
          (one (F:=item70) bank 70 (by decide) rfl checked70)
          (one (F:=item71) bank 71 (by decide) rfl checked71))))

theorem part8 : Receipt bank 72 9 10267830264000 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 72 (by decide))
        (one (F:=item73) bank 73 (by decide) rfl checked73))
      (Receipt.join
        (one (F:=item74) bank 74 (by decide) rfl checked74)
        (zero bank 75 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item76) bank 76 (by decide) rfl checked76)
        (one (F:=item77) bank 77 (by decide) rfl checked77))
      (Receipt.join
        (zero bank 78 (by decide))
        (Receipt.join
          (one (F:=item79) bank 79 (by decide) rfl checked79)
          (one (F:=item80) bank 80 (by decide) rfl checked80))))

theorem part9 : Receipt bank 81 9 8177109679568 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 81 (by decide))
        (one (F:=item82) bank 82 (by decide) rfl checked82))
      (Receipt.join
        (one (F:=item83) bank 83 (by decide) rfl checked83)
        (zero bank 84 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item85) bank 85 (by decide) rfl checked85)
        (one (F:=item86) bank 86 (by decide) rfl checked86))
      (Receipt.join
        (zero bank 87 (by decide))
        (Receipt.join
          (one (F:=item88) bank 88 (by decide) rfl checked88)
          (one (F:=item89) bank 89 (by decide) rfl checked89))))

theorem part10 : Receipt bank 90 9 15321744982976 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 90 (by decide))
        (one (F:=item91) bank 91 (by decide) rfl checked91))
      (Receipt.join
        (one (F:=item92) bank 92 (by decide) rfl checked92)
        (zero bank 93 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item94) bank 94 (by decide) rfl checked94)
        (one (F:=item95) bank 95 (by decide) rfl checked95))
      (Receipt.join
        (zero bank 96 (by decide))
        (Receipt.join
          (one (F:=item97) bank 97 (by decide) rfl checked97)
          (one (F:=item98) bank 98 (by decide) rfl checked98))))

theorem part11 : Receipt bank 99 9 18031925853760 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 99 (by decide))
        (one (F:=item100) bank 100 (by decide) rfl checked100))
      (Receipt.join
        (one (F:=item101) bank 101 (by decide) rfl checked101)
        (zero bank 102 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item103) bank 103 (by decide) rfl checked103)
        (one (F:=item104) bank 104 (by decide) rfl checked104))
      (Receipt.join
        (zero bank 105 (by decide))
        (Receipt.join
          (one (F:=item106) bank 106 (by decide) rfl checked106)
          (one (F:=item107) bank 107 (by decide) rfl checked107))))

theorem part12 : Receipt bank 108 9 7257810367424 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 108 (by decide))
        (one (F:=item109) bank 109 (by decide) rfl checked109))
      (Receipt.join
        (one (F:=item110) bank 110 (by decide) rfl checked110)
        (zero bank 111 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item112) bank 112 (by decide) rfl checked112)
        (one (F:=item113) bank 113 (by decide) rfl checked113))
      (Receipt.join
        (zero bank 114 (by decide))
        (Receipt.join
          (one (F:=item115) bank 115 (by decide) rfl checked115)
          (one (F:=item116) bank 116 (by decide) rfl checked116))))

theorem part13 : Receipt bank 117 9 19845622636624 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 117 (by decide))
        (one (F:=item118) bank 118 (by decide) rfl checked118))
      (Receipt.join
        (one (F:=item119) bank 119 (by decide) rfl checked119)
        (zero bank 120 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item121) bank 121 (by decide) rfl checked121)
        (one (F:=item122) bank 122 (by decide) rfl checked122))
      (Receipt.join
        (zero bank 123 (by decide))
        (Receipt.join
          (one (F:=item124) bank 124 (by decide) rfl checked124)
          (one (F:=item125) bank 125 (by decide) rfl checked125))))

theorem part14 : Receipt bank 126 9 9659819255040 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 126 (by decide))
        (one (F:=item127) bank 127 (by decide) rfl checked127))
      (Receipt.join
        (one (F:=item128) bank 128 (by decide) rfl checked128)
        (zero bank 129 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item130) bank 130 (by decide) rfl checked130)
        (one (F:=item131) bank 131 (by decide) rfl checked131))
      (Receipt.join
        (zero bank 132 (by decide))
        (Receipt.join
          (one (F:=item133) bank 133 (by decide) rfl checked133)
          (one (F:=item134) bank 134 (by decide) rfl checked134))))

theorem part15 : Receipt bank 135 9 16315090892256 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 135 (by decide))
        (one (F:=item136) bank 136 (by decide) rfl checked136))
      (Receipt.join
        (one (F:=item137) bank 137 (by decide) rfl checked137)
        (zero bank 138 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item139) bank 139 (by decide) rfl checked139)
        (one (F:=item140) bank 140 (by decide) rfl checked140))
      (Receipt.join
        (zero bank 141 (by decide))
        (Receipt.join
          (one (F:=item142) bank 142 (by decide) rfl checked142)
          (one (F:=item143) bank 143 (by decide) rfl checked143))))

theorem part16 : Receipt bank 144 9 14325982062640 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 144 (by decide))
        (one (F:=item145) bank 145 (by decide) rfl checked145))
      (Receipt.join
        (one (F:=item146) bank 146 (by decide) rfl checked146)
        (zero bank 147 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item148) bank 148 (by decide) rfl checked148)
        (one (F:=item149) bank 149 (by decide) rfl checked149))
      (Receipt.join
        (zero bank 150 (by decide))
        (Receipt.join
          (one (F:=item151) bank 151 (by decide) rfl checked151)
          (one (F:=item152) bank 152 (by decide) rfl checked152))))

theorem part17 : Receipt bank 153 9 20219888032384 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 153 (by decide))
        (one (F:=item154) bank 154 (by decide) rfl checked154))
      (Receipt.join
        (one (F:=item155) bank 155 (by decide) rfl checked155)
        (zero bank 156 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item157) bank 157 (by decide) rfl checked157)
        (one (F:=item158) bank 158 (by decide) rfl checked158))
      (Receipt.join
        (zero bank 159 (by decide))
        (Receipt.join
          (one (F:=item160) bank 160 (by decide) rfl checked160)
          (one (F:=item161) bank 161 (by decide) rfl checked161))))

theorem part18 : Receipt bank 162 9 10171752626112 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 162 (by decide))
        (one (F:=item163) bank 163 (by decide) rfl checked163))
      (Receipt.join
        (one (F:=item164) bank 164 (by decide) rfl checked164)
        (zero bank 165 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item166) bank 166 (by decide) rfl checked166)
        (one (F:=item167) bank 167 (by decide) rfl checked167))
      (Receipt.join
        (zero bank 168 (by decide))
        (Receipt.join
          (one (F:=item169) bank 169 (by decide) rfl checked169)
          (one (F:=item170) bank 170 (by decide) rfl checked170))))

theorem part19 : Receipt bank 171 9 11398175258224 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 171 (by decide))
        (one (F:=item172) bank 172 (by decide) rfl checked172))
      (Receipt.join
        (one (F:=item173) bank 173 (by decide) rfl checked173)
        (zero bank 174 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item175) bank 175 (by decide) rfl checked175)
        (one (F:=item176) bank 176 (by decide) rfl checked176))
      (Receipt.join
        (zero bank 177 (by decide))
        (Receipt.join
          (one (F:=item178) bank 178 (by decide) rfl checked178)
          (one (F:=item179) bank 179 (by decide) rfl checked179))))

theorem part20 : Receipt bank 180 9 20203400063888 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 180 (by decide))
        (one (F:=item181) bank 181 (by decide) rfl checked181))
      (Receipt.join
        (one (F:=item182) bank 182 (by decide) rfl checked182)
        (zero bank 183 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item184) bank 184 (by decide) rfl checked184)
        (one (F:=item185) bank 185 (by decide) rfl checked185))
      (Receipt.join
        (zero bank 186 (by decide))
        (Receipt.join
          (one (F:=item187) bank 187 (by decide) rfl checked187)
          (one (F:=item188) bank 188 (by decide) rfl checked188))))

theorem part21 : Receipt bank 189 9 8528503876368 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 189 (by decide))
        (one (F:=item190) bank 190 (by decide) rfl checked190))
      (Receipt.join
        (one (F:=item191) bank 191 (by decide) rfl checked191)
        (zero bank 192 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item193) bank 193 (by decide) rfl checked193)
        (one (F:=item194) bank 194 (by decide) rfl checked194))
      (Receipt.join
        (zero bank 195 (by decide))
        (Receipt.join
          (one (F:=item196) bank 196 (by decide) rfl checked196)
          (one (F:=item197) bank 197 (by decide) rfl checked197))))

theorem part22 : Receipt bank 198 9 20390629448096 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 198 (by decide))
        (one (F:=item199) bank 199 (by decide) rfl checked199))
      (Receipt.join
        (one (F:=item200) bank 200 (by decide) rfl checked200)
        (zero bank 201 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item202) bank 202 (by decide) rfl checked202)
        (one (F:=item203) bank 203 (by decide) rfl checked203))
      (Receipt.join
        (zero bank 204 (by decide))
        (Receipt.join
          (one (F:=item205) bank 205 (by decide) rfl checked205)
          (one (F:=item206) bank 206 (by decide) rfl checked206))))

theorem part23 : Receipt bank 207 9 10618842932304 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 207 (by decide))
        (one (F:=item208) bank 208 (by decide) rfl checked208))
      (Receipt.join
        (one (F:=item209) bank 209 (by decide) rfl checked209)
        (zero bank 210 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item211) bank 211 (by decide) rfl checked211)
        (one (F:=item212) bank 212 (by decide) rfl checked212))
      (Receipt.join
        (zero bank 213 (by decide))
        (Receipt.join
          (one (F:=item214) bank 214 (by decide) rfl checked214)
          (one (F:=item215) bank 215 (by decide) rfl checked215))))

theorem part24 : Receipt bank 216 9 9111110192032 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 216 (by decide))
        (one (F:=item217) bank 217 (by decide) rfl checked217))
      (Receipt.join
        (one (F:=item218) bank 218 (by decide) rfl checked218)
        (zero bank 219 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item220) bank 220 (by decide) rfl checked220)
        (one (F:=item221) bank 221 (by decide) rfl checked221))
      (Receipt.join
        (zero bank 222 (by decide))
        (Receipt.join
          (one (F:=item223) bank 223 (by decide) rfl checked223)
          (one (F:=item224) bank 224 (by decide) rfl checked224))))

theorem part25 : Receipt bank 225 9 13754961192960 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 225 (by decide))
        (one (F:=item226) bank 226 (by decide) rfl checked226))
      (Receipt.join
        (one (F:=item227) bank 227 (by decide) rfl checked227)
        (zero bank 228 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item229) bank 229 (by decide) rfl checked229)
        (one (F:=item230) bank 230 (by decide) rfl checked230))
      (Receipt.join
        (zero bank 231 (by decide))
        (Receipt.join
          (one (F:=item232) bank 232 (by decide) rfl checked232)
          (one (F:=item233) bank 233 (by decide) rfl checked233))))

theorem part26 : Receipt bank 234 9 27415003498480 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 234 (by decide))
        (one (F:=item235) bank 235 (by decide) rfl checked235))
      (Receipt.join
        (one (F:=item236) bank 236 (by decide) rfl checked236)
        (zero bank 237 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item238) bank 238 (by decide) rfl checked238)
        (one (F:=item239) bank 239 (by decide) rfl checked239))
      (Receipt.join
        (zero bank 240 (by decide))
        (Receipt.join
          (one (F:=item241) bank 241 (by decide) rfl checked241)
          (one (F:=item242) bank 242 (by decide) rfl checked242))))

theorem part27 : Receipt bank 243 9 12830469147840 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 243 (by decide))
        (one (F:=item244) bank 244 (by decide) rfl checked244))
      (Receipt.join
        (one (F:=item245) bank 245 (by decide) rfl checked245)
        (zero bank 246 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item247) bank 247 (by decide) rfl checked247)
        (one (F:=item248) bank 248 (by decide) rfl checked248))
      (Receipt.join
        (zero bank 249 (by decide))
        (Receipt.join
          (one (F:=item250) bank 250 (by decide) rfl checked250)
          (one (F:=item251) bank 251 (by decide) rfl checked251))))

theorem part28 : Receipt bank 252 9 11172585923216 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 252 (by decide))
        (one (F:=item253) bank 253 (by decide) rfl checked253))
      (Receipt.join
        (one (F:=item254) bank 254 (by decide) rfl checked254)
        (zero bank 255 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item256) bank 256 (by decide) rfl checked256)
        (one (F:=item257) bank 257 (by decide) rfl checked257))
      (Receipt.join
        (zero bank 258 (by decide))
        (Receipt.join
          (one (F:=item259) bank 259 (by decide) rfl checked259)
          (one (F:=item260) bank 260 (by decide) rfl checked260))))

theorem part29 : Receipt bank 261 9 16121935285296 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 261 (by decide))
        (one (F:=item262) bank 262 (by decide) rfl checked262))
      (Receipt.join
        (one (F:=item263) bank 263 (by decide) rfl checked263)
        (zero bank 264 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item265) bank 265 (by decide) rfl checked265)
        (one (F:=item266) bank 266 (by decide) rfl checked266))
      (Receipt.join
        (zero bank 267 (by decide))
        (Receipt.join
          (one (F:=item268) bank 268 (by decide) rfl checked268)
          (one (F:=item269) bank 269 (by decide) rfl checked269))))

theorem part30 : Receipt bank 270 9 8805210586256 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 270 (by decide))
        (one (F:=item271) bank 271 (by decide) rfl checked271))
      (Receipt.join
        (one (F:=item272) bank 272 (by decide) rfl checked272)
        (zero bank 273 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item274) bank 274 (by decide) rfl checked274)
        (one (F:=item275) bank 275 (by decide) rfl checked275))
      (Receipt.join
        (zero bank 276 (by decide))
        (Receipt.join
          (one (F:=item277) bank 277 (by decide) rfl checked277)
          (one (F:=item278) bank 278 (by decide) rfl checked278))))

theorem part31 : Receipt bank 279 9 11360914162672 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 279 (by decide))
        (one (F:=item280) bank 280 (by decide) rfl checked280))
      (Receipt.join
        (one (F:=item281) bank 281 (by decide) rfl checked281)
        (zero bank 282 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item283) bank 283 (by decide) rfl checked283)
        (one (F:=item284) bank 284 (by decide) rfl checked284))
      (Receipt.join
        (zero bank 285 (by decide))
        (Receipt.join
          (one (F:=item286) bank 286 (by decide) rfl checked286)
          (one (F:=item287) bank 287 (by decide) rfl checked287))))

theorem part32 : Receipt bank 288 9 8120307444160 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 288 (by decide))
        (one (F:=item289) bank 289 (by decide) rfl checked289))
      (Receipt.join
        (one (F:=item290) bank 290 (by decide) rfl checked290)
        (zero bank 291 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item292) bank 292 (by decide) rfl checked292)
        (one (F:=item293) bank 293 (by decide) rfl checked293))
      (Receipt.join
        (zero bank 294 (by decide))
        (Receipt.join
          (one (F:=item295) bank 295 (by decide) rfl checked295)
          (one (F:=item296) bank 296 (by decide) rfl checked296))))

theorem part33 : Receipt bank 297 9 8245149806240 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 297 (by decide))
        (one (F:=item298) bank 298 (by decide) rfl checked298))
      (Receipt.join
        (one (F:=item299) bank 299 (by decide) rfl checked299)
        (zero bank 300 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item301) bank 301 (by decide) rfl checked301)
        (one (F:=item302) bank 302 (by decide) rfl checked302))
      (Receipt.join
        (zero bank 303 (by decide))
        (Receipt.join
          (one (F:=item304) bank 304 (by decide) rfl checked304)
          (one (F:=item305) bank 305 (by decide) rfl checked305))))

theorem part34 : Receipt bank 306 9 12432241831216 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 306 (by decide))
        (one (F:=item307) bank 307 (by decide) rfl checked307))
      (Receipt.join
        (one (F:=item308) bank 308 (by decide) rfl checked308)
        (zero bank 309 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item310) bank 310 (by decide) rfl checked310)
        (one (F:=item311) bank 311 (by decide) rfl checked311))
      (Receipt.join
        (zero bank 312 (by decide))
        (Receipt.join
          (one (F:=item313) bank 313 (by decide) rfl checked313)
          (one (F:=item314) bank 314 (by decide) rfl checked314))))

theorem part35 : Receipt bank 315 9 14521523554592 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 315 (by decide))
        (one (F:=item316) bank 316 (by decide) rfl checked316))
      (Receipt.join
        (one (F:=item317) bank 317 (by decide) rfl checked317)
        (zero bank 318 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item319) bank 319 (by decide) rfl checked319)
        (one (F:=item320) bank 320 (by decide) rfl checked320))
      (Receipt.join
        (zero bank 321 (by decide))
        (Receipt.join
          (one (F:=item322) bank 322 (by decide) rfl checked322)
          (one (F:=item323) bank 323 (by decide) rfl checked323))))

theorem part36 : Receipt bank 324 9 10086579515264 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 324 (by decide))
        (one (F:=item325) bank 325 (by decide) rfl checked325))
      (Receipt.join
        (one (F:=item326) bank 326 (by decide) rfl checked326)
        (zero bank 327 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item328) bank 328 (by decide) rfl checked328)
        (one (F:=item329) bank 329 (by decide) rfl checked329))
      (Receipt.join
        (zero bank 330 (by decide))
        (Receipt.join
          (one (F:=item331) bank 331 (by decide) rfl checked331)
          (one (F:=item332) bank 332 (by decide) rfl checked332))))

theorem part37 : Receipt bank 333 9 15625435539504 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 333 (by decide))
        (one (F:=item334) bank 334 (by decide) rfl checked334))
      (Receipt.join
        (one (F:=item335) bank 335 (by decide) rfl checked335)
        (zero bank 336 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item337) bank 337 (by decide) rfl checked337)
        (one (F:=item338) bank 338 (by decide) rfl checked338))
      (Receipt.join
        (zero bank 339 (by decide))
        (Receipt.join
          (one (F:=item340) bank 340 (by decide) rfl checked340)
          (one (F:=item341) bank 341 (by decide) rfl checked341))))

theorem part38 : Receipt bank 342 9 16402203732656 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 342 (by decide))
        (one (F:=item343) bank 343 (by decide) rfl checked343))
      (Receipt.join
        (one (F:=item344) bank 344 (by decide) rfl checked344)
        (zero bank 345 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item346) bank 346 (by decide) rfl checked346)
        (one (F:=item347) bank 347 (by decide) rfl checked347))
      (Receipt.join
        (zero bank 348 (by decide))
        (Receipt.join
          (one (F:=item349) bank 349 (by decide) rfl checked349)
          (one (F:=item350) bank 350 (by decide) rfl checked350))))

theorem part39 : Receipt bank 351 9 7162265497296 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 351 (by decide))
        (one (F:=item352) bank 352 (by decide) rfl checked352))
      (Receipt.join
        (one (F:=item353) bank 353 (by decide) rfl checked353)
        (zero bank 354 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item355) bank 355 (by decide) rfl checked355)
        (one (F:=item356) bank 356 (by decide) rfl checked356))
      (Receipt.join
        (zero bank 357 (by decide))
        (Receipt.join
          (one (F:=item358) bank 358 (by decide) rfl checked358)
          (one (F:=item359) bank 359 (by decide) rfl checked359))))

theorem part40 : Receipt bank 360 9 17937026743936 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 360 (by decide))
        (one (F:=item361) bank 361 (by decide) rfl checked361))
      (Receipt.join
        (one (F:=item362) bank 362 (by decide) rfl checked362)
        (zero bank 363 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item364) bank 364 (by decide) rfl checked364)
        (one (F:=item365) bank 365 (by decide) rfl checked365))
      (Receipt.join
        (zero bank 366 (by decide))
        (Receipt.join
          (one (F:=item367) bank 367 (by decide) rfl checked367)
          (one (F:=item368) bank 368 (by decide) rfl checked368))))

theorem part41 : Receipt bank 369 9 11150333562736 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 369 (by decide))
        (one (F:=item370) bank 370 (by decide) rfl checked370))
      (Receipt.join
        (one (F:=item371) bank 371 (by decide) rfl checked371)
        (zero bank 372 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item373) bank 373 (by decide) rfl checked373)
        (one (F:=item374) bank 374 (by decide) rfl checked374))
      (Receipt.join
        (zero bank 375 (by decide))
        (Receipt.join
          (one (F:=item376) bank 376 (by decide) rfl checked376)
          (one (F:=item377) bank 377 (by decide) rfl checked377))))

theorem part42 : Receipt bank 378 9 10227571180336 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 378 (by decide))
        (one (F:=item379) bank 379 (by decide) rfl checked379))
      (Receipt.join
        (one (F:=item380) bank 380 (by decide) rfl checked380)
        (zero bank 381 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item382) bank 382 (by decide) rfl checked382)
        (one (F:=item383) bank 383 (by decide) rfl checked383))
      (Receipt.join
        (zero bank 384 (by decide))
        (Receipt.join
          (one (F:=item385) bank 385 (by decide) rfl checked385)
          (one (F:=item386) bank 386 (by decide) rfl checked386))))

theorem part43 : Receipt bank 387 9 18170038198128 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 387 (by decide))
        (one (F:=item388) bank 388 (by decide) rfl checked388))
      (Receipt.join
        (one (F:=item389) bank 389 (by decide) rfl checked389)
        (zero bank 390 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item391) bank 391 (by decide) rfl checked391)
        (one (F:=item392) bank 392 (by decide) rfl checked392))
      (Receipt.join
        (zero bank 393 (by decide))
        (Receipt.join
          (one (F:=item394) bank 394 (by decide) rfl checked394)
          (one (F:=item395) bank 395 (by decide) rfl checked395))))

theorem part44 : Receipt bank 396 9 14508822849520 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 396 (by decide))
        (one (F:=item397) bank 397 (by decide) rfl checked397))
      (Receipt.join
        (one (F:=item398) bank 398 (by decide) rfl checked398)
        (zero bank 399 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item400) bank 400 (by decide) rfl checked400)
        (one (F:=item401) bank 401 (by decide) rfl checked401))
      (Receipt.join
        (zero bank 402 (by decide))
        (Receipt.join
          (one (F:=item403) bank 403 (by decide) rfl checked403)
          (one (F:=item404) bank 404 (by decide) rfl checked404))))

theorem part45 : Receipt bank 405 9 14174644416576 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 405 (by decide))
        (one (F:=item406) bank 406 (by decide) rfl checked406))
      (Receipt.join
        (one (F:=item407) bank 407 (by decide) rfl checked407)
        (zero bank 408 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item409) bank 409 (by decide) rfl checked409)
        (one (F:=item410) bank 410 (by decide) rfl checked410))
      (Receipt.join
        (zero bank 411 (by decide))
        (Receipt.join
          (one (F:=item412) bank 412 (by decide) rfl checked412)
          (one (F:=item413) bank 413 (by decide) rfl checked413))))

theorem part46 : Receipt bank 414 9 13656533121520 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 414 (by decide))
        (one (F:=item415) bank 415 (by decide) rfl checked415))
      (Receipt.join
        (one (F:=item416) bank 416 (by decide) rfl checked416)
        (zero bank 417 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item418) bank 418 (by decide) rfl checked418)
        (one (F:=item419) bank 419 (by decide) rfl checked419))
      (Receipt.join
        (zero bank 420 (by decide))
        (Receipt.join
          (one (F:=item421) bank 421 (by decide) rfl checked421)
          (one (F:=item422) bank 422 (by decide) rfl checked422))))

theorem part47 : Receipt bank 423 9 14490681218064 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 423 (by decide))
        (one (F:=item424) bank 424 (by decide) rfl checked424))
      (Receipt.join
        (one (F:=item425) bank 425 (by decide) rfl checked425)
        (zero bank 426 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item427) bank 427 (by decide) rfl checked427)
        (one (F:=item428) bank 428 (by decide) rfl checked428))
      (Receipt.join
        (zero bank 429 (by decide))
        (Receipt.join
          (one (F:=item430) bank 430 (by decide) rfl checked430)
          (one (F:=item431) bank 431 (by decide) rfl checked431))))

theorem part48 : Receipt bank 432 9 9571433201952 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 432 (by decide))
        (one (F:=item433) bank 433 (by decide) rfl checked433))
      (Receipt.join
        (one (F:=item434) bank 434 (by decide) rfl checked434)
        (zero bank 435 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item436) bank 436 (by decide) rfl checked436)
        (one (F:=item437) bank 437 (by decide) rfl checked437))
      (Receipt.join
        (zero bank 438 (by decide))
        (Receipt.join
          (one (F:=item439) bank 439 (by decide) rfl checked439)
          (one (F:=item440) bank 440 (by decide) rfl checked440))))

theorem part49 : Receipt bank 441 9 20224339625728 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 441 (by decide))
        (one (F:=item442) bank 442 (by decide) rfl checked442))
      (Receipt.join
        (one (F:=item443) bank 443 (by decide) rfl checked443)
        (zero bank 444 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item445) bank 445 (by decide) rfl checked445)
        (one (F:=item446) bank 446 (by decide) rfl checked446))
      (Receipt.join
        (zero bank 447 (by decide))
        (Receipt.join
          (one (F:=item448) bank 448 (by decide) rfl checked448)
          (one (F:=item449) bank 449 (by decide) rfl checked449))))

theorem part50 : Receipt bank 450 9 8445103679904 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 450 (by decide))
        (one (F:=item451) bank 451 (by decide) rfl checked451))
      (Receipt.join
        (one (F:=item452) bank 452 (by decide) rfl checked452)
        (zero bank 453 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item454) bank 454 (by decide) rfl checked454)
        (one (F:=item455) bank 455 (by decide) rfl checked455))
      (Receipt.join
        (zero bank 456 (by decide))
        (Receipt.join
          (one (F:=item457) bank 457 (by decide) rfl checked457)
          (one (F:=item458) bank 458 (by decide) rfl checked458))))

theorem part51 : Receipt bank 459 9 9246768684464 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 459 (by decide))
        (one (F:=item460) bank 460 (by decide) rfl checked460))
      (Receipt.join
        (one (F:=item461) bank 461 (by decide) rfl checked461)
        (zero bank 462 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item463) bank 463 (by decide) rfl checked463)
        (one (F:=item464) bank 464 (by decide) rfl checked464))
      (Receipt.join
        (zero bank 465 (by decide))
        (Receipt.join
          (one (F:=item466) bank 466 (by decide) rfl checked466)
          (one (F:=item467) bank 467 (by decide) rfl checked467))))

theorem part52 : Receipt bank 468 9 11184214585616 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 468 (by decide))
        (one (F:=item469) bank 469 (by decide) rfl checked469))
      (Receipt.join
        (one (F:=item470) bank 470 (by decide) rfl checked470)
        (zero bank 471 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item472) bank 472 (by decide) rfl checked472)
        (one (F:=item473) bank 473 (by decide) rfl checked473))
      (Receipt.join
        (zero bank 474 (by decide))
        (Receipt.join
          (one (F:=item475) bank 475 (by decide) rfl checked475)
          (one (F:=item476) bank 476 (by decide) rfl checked476))))

theorem part53 : Receipt bank 477 9 21577678494128 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 477 (by decide))
        (one (F:=item478) bank 478 (by decide) rfl checked478))
      (Receipt.join
        (one (F:=item479) bank 479 (by decide) rfl checked479)
        (zero bank 480 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item481) bank 481 (by decide) rfl checked481)
        (one (F:=item482) bank 482 (by decide) rfl checked482))
      (Receipt.join
        (zero bank 483 (by decide))
        (Receipt.join
          (one (F:=item484) bank 484 (by decide) rfl checked484)
          (one (F:=item485) bank 485 (by decide) rfl checked485))))

theorem part54 : Receipt bank 486 9 11068301284448 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 486 (by decide))
        (one (F:=item487) bank 487 (by decide) rfl checked487))
      (Receipt.join
        (one (F:=item488) bank 488 (by decide) rfl checked488)
        (zero bank 489 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item490) bank 490 (by decide) rfl checked490)
        (one (F:=item491) bank 491 (by decide) rfl checked491))
      (Receipt.join
        (zero bank 492 (by decide))
        (Receipt.join
          (one (F:=item493) bank 493 (by decide) rfl checked493)
          (one (F:=item494) bank 494 (by decide) rfl checked494))))

theorem part55 : Receipt bank 495 9 14102972631872 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 495 (by decide))
        (one (F:=item496) bank 496 (by decide) rfl checked496))
      (Receipt.join
        (one (F:=item497) bank 497 (by decide) rfl checked497)
        (zero bank 498 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item499) bank 499 (by decide) rfl checked499)
        (one (F:=item500) bank 500 (by decide) rfl checked500))
      (Receipt.join
        (zero bank 501 (by decide))
        (Receipt.join
          (one (F:=item502) bank 502 (by decide) rfl checked502)
          (one (F:=item503) bank 503 (by decide) rfl checked503))))

theorem part56 : Receipt bank 504 9 15036404255984 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 504 (by decide))
        (one (F:=item505) bank 505 (by decide) rfl checked505))
      (Receipt.join
        (one (F:=item506) bank 506 (by decide) rfl checked506)
        (zero bank 507 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item508) bank 508 (by decide) rfl checked508)
        (one (F:=item509) bank 509 (by decide) rfl checked509))
      (Receipt.join
        (zero bank 510 (by decide))
        (Receipt.join
          (one (F:=item511) bank 511 (by decide) rfl checked511)
          (one (F:=item512) bank 512 (by decide) rfl checked512))))

theorem part57 : Receipt bank 513 9 8129823229712 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 513 (by decide))
        (one (F:=item514) bank 514 (by decide) rfl checked514))
      (Receipt.join
        (one (F:=item515) bank 515 (by decide) rfl checked515)
        (zero bank 516 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item517) bank 517 (by decide) rfl checked517)
        (one (F:=item518) bank 518 (by decide) rfl checked518))
      (Receipt.join
        (zero bank 519 (by decide))
        (Receipt.join
          (one (F:=item520) bank 520 (by decide) rfl checked520)
          (one (F:=item521) bank 521 (by decide) rfl checked521))))

theorem part58 : Receipt bank 522 9 13629108910144 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 522 (by decide))
        (one (F:=item523) bank 523 (by decide) rfl checked523))
      (Receipt.join
        (one (F:=item524) bank 524 (by decide) rfl checked524)
        (zero bank 525 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item526) bank 526 (by decide) rfl checked526)
        (one (F:=item527) bank 527 (by decide) rfl checked527))
      (Receipt.join
        (zero bank 528 (by decide))
        (Receipt.join
          (one (F:=item529) bank 529 (by decide) rfl checked529)
          (one (F:=item530) bank 530 (by decide) rfl checked530))))

theorem part59 : Receipt bank 531 9 8743833866688 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 531 (by decide))
        (one (F:=item532) bank 532 (by decide) rfl checked532))
      (Receipt.join
        (one (F:=item533) bank 533 (by decide) rfl checked533)
        (zero bank 534 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item535) bank 535 (by decide) rfl checked535)
        (one (F:=item536) bank 536 (by decide) rfl checked536))
      (Receipt.join
        (zero bank 537 (by decide))
        (Receipt.join
          (one (F:=item538) bank 538 (by decide) rfl checked538)
          (one (F:=item539) bank 539 (by decide) rfl checked539))))

theorem part60 : Receipt bank 540 9 10987059971136 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 540 (by decide))
        (one (F:=item541) bank 541 (by decide) rfl checked541))
      (Receipt.join
        (one (F:=item542) bank 542 (by decide) rfl checked542)
        (zero bank 543 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item544) bank 544 (by decide) rfl checked544)
        (one (F:=item545) bank 545 (by decide) rfl checked545))
      (Receipt.join
        (zero bank 546 (by decide))
        (Receipt.join
          (one (F:=item547) bank 547 (by decide) rfl checked547)
          (one (F:=item548) bank 548 (by decide) rfl checked548))))

theorem part61 : Receipt bank 549 9 11608598085200 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 549 (by decide))
        (one (F:=item550) bank 550 (by decide) rfl checked550))
      (Receipt.join
        (one (F:=item551) bank 551 (by decide) rfl checked551)
        (zero bank 552 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item553) bank 553 (by decide) rfl checked553)
        (one (F:=item554) bank 554 (by decide) rfl checked554))
      (Receipt.join
        (zero bank 555 (by decide))
        (Receipt.join
          (one (F:=item556) bank 556 (by decide) rfl checked556)
          (one (F:=item557) bank 557 (by decide) rfl checked557))))

theorem part62 : Receipt bank 558 9 12515959862624 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 558 (by decide))
        (one (F:=item559) bank 559 (by decide) rfl checked559))
      (Receipt.join
        (one (F:=item560) bank 560 (by decide) rfl checked560)
        (zero bank 561 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item562) bank 562 (by decide) rfl checked562)
        (one (F:=item563) bank 563 (by decide) rfl checked563))
      (Receipt.join
        (zero bank 564 (by decide))
        (Receipt.join
          (one (F:=item565) bank 565 (by decide) rfl checked565)
          (one (F:=item566) bank 566 (by decide) rfl checked566))))

theorem part63 : Receipt bank 567 9 7557680478192 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 567 (by decide))
        (one (F:=item568) bank 568 (by decide) rfl checked568))
      (Receipt.join
        (one (F:=item569) bank 569 (by decide) rfl checked569)
        (zero bank 570 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item571) bank 571 (by decide) rfl checked571)
        (one (F:=item572) bank 572 (by decide) rfl checked572))
      (Receipt.join
        (zero bank 573 (by decide))
        (Receipt.join
          (one (F:=item574) bank 574 (by decide) rfl checked574)
          (one (F:=item575) bank 575 (by decide) rfl checked575))))

theorem part64 : Receipt bank 576 9 13228549768720 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 576 (by decide))
        (one (F:=item577) bank 577 (by decide) rfl checked577))
      (Receipt.join
        (one (F:=item578) bank 578 (by decide) rfl checked578)
        (zero bank 579 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item580) bank 580 (by decide) rfl checked580)
        (one (F:=item581) bank 581 (by decide) rfl checked581))
      (Receipt.join
        (zero bank 582 (by decide))
        (Receipt.join
          (one (F:=item583) bank 583 (by decide) rfl checked583)
          (one (F:=item584) bank 584 (by decide) rfl checked584))))

theorem part65 : Receipt bank 585 9 21232452906232 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 585 (by decide))
        (one (F:=item586) bank 586 (by decide) rfl checked586))
      (Receipt.join
        (one (F:=item587) bank 587 (by decide) rfl checked587)
        (zero bank 588 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item589) bank 589 (by decide) rfl checked589)
        (one (F:=item590) bank 590 (by decide) rfl checked590))
      (Receipt.join
        (zero bank 591 (by decide))
        (Receipt.join
          (one (F:=item592) bank 592 (by decide) rfl checked592)
          (one (F:=item593) bank 593 (by decide) rfl checked593))))

theorem part66 : Receipt bank 594 9 8741261951056 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 594 (by decide))
        (one (F:=item595) bank 595 (by decide) rfl checked595))
      (Receipt.join
        (one (F:=item596) bank 596 (by decide) rfl checked596)
        (zero bank 597 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item598) bank 598 (by decide) rfl checked598)
        (one (F:=item599) bank 599 (by decide) rfl checked599))
      (Receipt.join
        (zero bank 600 (by decide))
        (Receipt.join
          (one (F:=item601) bank 601 (by decide) rfl checked601)
          (one (F:=item602) bank 602 (by decide) rfl checked602))))

theorem part67 : Receipt bank 603 9 17486255937312 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 603 (by decide))
        (one (F:=item604) bank 604 (by decide) rfl checked604))
      (Receipt.join
        (one (F:=item605) bank 605 (by decide) rfl checked605)
        (zero bank 606 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item607) bank 607 (by decide) rfl checked607)
        (one (F:=item608) bank 608 (by decide) rfl checked608))
      (Receipt.join
        (zero bank 609 (by decide))
        (Receipt.join
          (one (F:=item610) bank 610 (by decide) rfl checked610)
          (one (F:=item611) bank 611 (by decide) rfl checked611))))

theorem part68 : Receipt bank 612 9 8317149538240 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 612 (by decide))
        (one (F:=item613) bank 613 (by decide) rfl checked613))
      (Receipt.join
        (one (F:=item614) bank 614 (by decide) rfl checked614)
        (zero bank 615 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item616) bank 616 (by decide) rfl checked616)
        (one (F:=item617) bank 617 (by decide) rfl checked617))
      (Receipt.join
        (zero bank 618 (by decide))
        (Receipt.join
          (one (F:=item619) bank 619 (by decide) rfl checked619)
          (one (F:=item620) bank 620 (by decide) rfl checked620))))

theorem part69 : Receipt bank 621 9 9633158033552 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 621 (by decide))
        (one (F:=item622) bank 622 (by decide) rfl checked622))
      (Receipt.join
        (one (F:=item623) bank 623 (by decide) rfl checked623)
        (zero bank 624 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item625) bank 625 (by decide) rfl checked625)
        (one (F:=item626) bank 626 (by decide) rfl checked626))
      (Receipt.join
        (zero bank 627 (by decide))
        (Receipt.join
          (one (F:=item628) bank 628 (by decide) rfl checked628)
          (one (F:=item629) bank 629 (by decide) rfl checked629))))

theorem part70 : Receipt bank 630 9 16070162913328 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 630 (by decide))
        (one (F:=item631) bank 631 (by decide) rfl checked631))
      (Receipt.join
        (one (F:=item632) bank 632 (by decide) rfl checked632)
        (zero bank 633 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item634) bank 634 (by decide) rfl checked634)
        (one (F:=item635) bank 635 (by decide) rfl checked635))
      (Receipt.join
        (zero bank 636 (by decide))
        (Receipt.join
          (one (F:=item637) bank 637 (by decide) rfl checked637)
          (one (F:=item638) bank 638 (by decide) rfl checked638))))

theorem part71 : Receipt bank 639 9 13127143197280 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 639 (by decide))
        (one (F:=item640) bank 640 (by decide) rfl checked640))
      (Receipt.join
        (one (F:=item641) bank 641 (by decide) rfl checked641)
        (zero bank 642 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item643) bank 643 (by decide) rfl checked643)
        (one (F:=item644) bank 644 (by decide) rfl checked644))
      (Receipt.join
        (zero bank 645 (by decide))
        (Receipt.join
          (one (F:=item646) bank 646 (by decide) rfl checked646)
          (one (F:=item647) bank 647 (by decide) rfl checked647))))

theorem part72 : Receipt bank 648 9 12879522572992 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 648 (by decide))
        (one (F:=item649) bank 649 (by decide) rfl checked649))
      (Receipt.join
        (one (F:=item650) bank 650 (by decide) rfl checked650)
        (zero bank 651 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item652) bank 652 (by decide) rfl checked652)
        (one (F:=item653) bank 653 (by decide) rfl checked653))
      (Receipt.join
        (zero bank 654 (by decide))
        (Receipt.join
          (one (F:=item655) bank 655 (by decide) rfl checked655)
          (one (F:=item656) bank 656 (by decide) rfl checked656))))

theorem part73 : Receipt bank 657 9 14047013942448 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 657 (by decide))
        (one (F:=item658) bank 658 (by decide) rfl checked658))
      (Receipt.join
        (one (F:=item659) bank 659 (by decide) rfl checked659)
        (zero bank 660 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item661) bank 661 (by decide) rfl checked661)
        (one (F:=item662) bank 662 (by decide) rfl checked662))
      (Receipt.join
        (zero bank 663 (by decide))
        (Receipt.join
          (one (F:=item664) bank 664 (by decide) rfl checked664)
          (one (F:=item665) bank 665 (by decide) rfl checked665))))

theorem part74 : Receipt bank 666 9 23330655486688 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 666 (by decide))
        (one (F:=item667) bank 667 (by decide) rfl checked667))
      (Receipt.join
        (one (F:=item668) bank 668 (by decide) rfl checked668)
        (zero bank 669 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item670) bank 670 (by decide) rfl checked670)
        (one (F:=item671) bank 671 (by decide) rfl checked671))
      (Receipt.join
        (zero bank 672 (by decide))
        (Receipt.join
          (one (F:=item673) bank 673 (by decide) rfl checked673)
          (one (F:=item674) bank 674 (by decide) rfl checked674))))

theorem part75 : Receipt bank 675 9 7921715941920 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 675 (by decide))
        (one (F:=item676) bank 676 (by decide) rfl checked676))
      (Receipt.join
        (one (F:=item677) bank 677 (by decide) rfl checked677)
        (zero bank 678 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item679) bank 679 (by decide) rfl checked679)
        (one (F:=item680) bank 680 (by decide) rfl checked680))
      (Receipt.join
        (zero bank 681 (by decide))
        (Receipt.join
          (one (F:=item682) bank 682 (by decide) rfl checked682)
          (one (F:=item683) bank 683 (by decide) rfl checked683))))

theorem part76 : Receipt bank 684 9 15019803167216 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 684 (by decide))
        (one (F:=item685) bank 685 (by decide) rfl checked685))
      (Receipt.join
        (one (F:=item686) bank 686 (by decide) rfl checked686)
        (zero bank 687 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item688) bank 688 (by decide) rfl checked688)
        (one (F:=item689) bank 689 (by decide) rfl checked689))
      (Receipt.join
        (zero bank 690 (by decide))
        (Receipt.join
          (one (F:=item691) bank 691 (by decide) rfl checked691)
          (one (F:=item692) bank 692 (by decide) rfl checked692))))

theorem part77 : Receipt bank 693 9 10382113106192 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 693 (by decide))
        (one (F:=item694) bank 694 (by decide) rfl checked694))
      (Receipt.join
        (one (F:=item695) bank 695 (by decide) rfl checked695)
        (zero bank 696 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item697) bank 697 (by decide) rfl checked697)
        (one (F:=item698) bank 698 (by decide) rfl checked698))
      (Receipt.join
        (zero bank 699 (by decide))
        (Receipt.join
          (one (F:=item700) bank 700 (by decide) rfl checked700)
          (one (F:=item701) bank 701 (by decide) rfl checked701))))

theorem part78 : Receipt bank 702 9 10239009359776 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 702 (by decide))
        (one (F:=item703) bank 703 (by decide) rfl checked703))
      (Receipt.join
        (one (F:=item704) bank 704 (by decide) rfl checked704)
        (zero bank 705 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item706) bank 706 (by decide) rfl checked706)
        (one (F:=item707) bank 707 (by decide) rfl checked707))
      (Receipt.join
        (zero bank 708 (by decide))
        (Receipt.join
          (one (F:=item709) bank 709 (by decide) rfl checked709)
          (one (F:=item710) bank 710 (by decide) rfl checked710))))

theorem part79 : Receipt bank 711 9 18023820010928 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 711 (by decide))
        (one (F:=item712) bank 712 (by decide) rfl checked712))
      (Receipt.join
        (one (F:=item713) bank 713 (by decide) rfl checked713)
        (zero bank 714 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item715) bank 715 (by decide) rfl checked715)
        (one (F:=item716) bank 716 (by decide) rfl checked716))
      (Receipt.join
        (zero bank 717 (by decide))
        (Receipt.join
          (one (F:=item718) bank 718 (by decide) rfl checked718)
          (one (F:=item719) bank 719 (by decide) rfl checked719))))

theorem part80 : Receipt bank 720 9 17198511588480 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 720 (by decide))
        (one (F:=item721) bank 721 (by decide) rfl checked721))
      (Receipt.join
        (one (F:=item722) bank 722 (by decide) rfl checked722)
        (zero bank 723 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item724) bank 724 (by decide) rfl checked724)
        (one (F:=item725) bank 725 (by decide) rfl checked725))
      (Receipt.join
        (zero bank 726 (by decide))
        (Receipt.join
          (one (F:=item727) bank 727 (by decide) rfl checked727)
          (one (F:=item728) bank 728 (by decide) rfl checked728))))

theorem part81 : Receipt bank 729 9 10290664736400 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 729 (by decide))
        (one (F:=item730) bank 730 (by decide) rfl checked730))
      (Receipt.join
        (one (F:=item731) bank 731 (by decide) rfl checked731)
        (zero bank 732 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item733) bank 733 (by decide) rfl checked733)
        (one (F:=item734) bank 734 (by decide) rfl checked734))
      (Receipt.join
        (zero bank 735 (by decide))
        (Receipt.join
          (one (F:=item736) bank 736 (by decide) rfl checked736)
          (one (F:=item737) bank 737 (by decide) rfl checked737))))

theorem part82 : Receipt bank 738 9 8904176423856 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 738 (by decide))
        (one (F:=item739) bank 739 (by decide) rfl checked739))
      (Receipt.join
        (one (F:=item740) bank 740 (by decide) rfl checked740)
        (zero bank 741 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item742) bank 742 (by decide) rfl checked742)
        (one (F:=item743) bank 743 (by decide) rfl checked743))
      (Receipt.join
        (zero bank 744 (by decide))
        (Receipt.join
          (one (F:=item745) bank 745 (by decide) rfl checked745)
          (one (F:=item746) bank 746 (by decide) rfl checked746))))

theorem part83 : Receipt bank 747 9 12128205482576 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 747 (by decide))
        (one (F:=item748) bank 748 (by decide) rfl checked748))
      (Receipt.join
        (one (F:=item749) bank 749 (by decide) rfl checked749)
        (zero bank 750 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item751) bank 751 (by decide) rfl checked751)
        (one (F:=item752) bank 752 (by decide) rfl checked752))
      (Receipt.join
        (zero bank 753 (by decide))
        (Receipt.join
          (one (F:=item754) bank 754 (by decide) rfl checked754)
          (one (F:=item755) bank 755 (by decide) rfl checked755))))

theorem part84 : Receipt bank 756 9 7917572933232 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 756 (by decide))
        (one (F:=item757) bank 757 (by decide) rfl checked757))
      (Receipt.join
        (one (F:=item758) bank 758 (by decide) rfl checked758)
        (zero bank 759 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item760) bank 760 (by decide) rfl checked760)
        (one (F:=item761) bank 761 (by decide) rfl checked761))
      (Receipt.join
        (zero bank 762 (by decide))
        (Receipt.join
          (one (F:=item763) bank 763 (by decide) rfl checked763)
          (one (F:=item764) bank 764 (by decide) rfl checked764))))

theorem part85 : Receipt bank 765 9 13566921560016 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 765 (by decide))
        (one (F:=item766) bank 766 (by decide) rfl checked766))
      (Receipt.join
        (one (F:=item767) bank 767 (by decide) rfl checked767)
        (zero bank 768 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item769) bank 769 (by decide) rfl checked769)
        (one (F:=item770) bank 770 (by decide) rfl checked770))
      (Receipt.join
        (zero bank 771 (by decide))
        (Receipt.join
          (one (F:=item772) bank 772 (by decide) rfl checked772)
          (one (F:=item773) bank 773 (by decide) rfl checked773))))

theorem part86 : Receipt bank 774 9 8635079137120 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 774 (by decide))
        (one (F:=item775) bank 775 (by decide) rfl checked775))
      (Receipt.join
        (one (F:=item776) bank 776 (by decide) rfl checked776)
        (zero bank 777 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item778) bank 778 (by decide) rfl checked778)
        (one (F:=item779) bank 779 (by decide) rfl checked779))
      (Receipt.join
        (zero bank 780 (by decide))
        (Receipt.join
          (one (F:=item781) bank 781 (by decide) rfl checked781)
          (one (F:=item782) bank 782 (by decide) rfl checked782))))

theorem part87 : Receipt bank 783 9 9319628993152 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 783 (by decide))
        (one (F:=item784) bank 784 (by decide) rfl checked784))
      (Receipt.join
        (one (F:=item785) bank 785 (by decide) rfl checked785)
        (zero bank 786 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item787) bank 787 (by decide) rfl checked787)
        (one (F:=item788) bank 788 (by decide) rfl checked788))
      (Receipt.join
        (zero bank 789 (by decide))
        (Receipt.join
          (one (F:=item790) bank 790 (by decide) rfl checked790)
          (one (F:=item791) bank 791 (by decide) rfl checked791))))

theorem part88 : Receipt bank 792 9 11581555799152 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 792 (by decide))
        (one (F:=item793) bank 793 (by decide) rfl checked793))
      (Receipt.join
        (one (F:=item794) bank 794 (by decide) rfl checked794)
        (zero bank 795 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item796) bank 796 (by decide) rfl checked796)
        (one (F:=item797) bank 797 (by decide) rfl checked797))
      (Receipt.join
        (zero bank 798 (by decide))
        (Receipt.join
          (one (F:=item799) bank 799 (by decide) rfl checked799)
          (one (F:=item800) bank 800 (by decide) rfl checked800))))

theorem part89 : Receipt bank 801 9 9682629231616 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 801 (by decide))
        (one (F:=item802) bank 802 (by decide) rfl checked802))
      (Receipt.join
        (one (F:=item803) bank 803 (by decide) rfl checked803)
        (zero bank 804 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item805) bank 805 (by decide) rfl checked805)
        (one (F:=item806) bank 806 (by decide) rfl checked806))
      (Receipt.join
        (zero bank 807 (by decide))
        (Receipt.join
          (one (F:=item808) bank 808 (by decide) rfl checked808)
          (one (F:=item809) bank 809 (by decide) rfl checked809))))

theorem part90 : Receipt bank 810 9 9291414792384 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 810 (by decide))
        (one (F:=item811) bank 811 (by decide) rfl checked811))
      (Receipt.join
        (one (F:=item812) bank 812 (by decide) rfl checked812)
        (zero bank 813 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item814) bank 814 (by decide) rfl checked814)
        (one (F:=item815) bank 815 (by decide) rfl checked815))
      (Receipt.join
        (zero bank 816 (by decide))
        (Receipt.join
          (one (F:=item817) bank 817 (by decide) rfl checked817)
          (one (F:=item818) bank 818 (by decide) rfl checked818))))

theorem part91 : Receipt bank 819 9 18715742438800 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 819 (by decide))
        (one (F:=item820) bank 820 (by decide) rfl checked820))
      (Receipt.join
        (one (F:=item821) bank 821 (by decide) rfl checked821)
        (zero bank 822 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item823) bank 823 (by decide) rfl checked823)
        (one (F:=item824) bank 824 (by decide) rfl checked824))
      (Receipt.join
        (zero bank 825 (by decide))
        (Receipt.join
          (one (F:=item826) bank 826 (by decide) rfl checked826)
          (one (F:=item827) bank 827 (by decide) rfl checked827))))

theorem part92 : Receipt bank 828 9 16836478901168 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 828 (by decide))
        (one (F:=item829) bank 829 (by decide) rfl checked829))
      (Receipt.join
        (one (F:=item830) bank 830 (by decide) rfl checked830)
        (zero bank 831 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item832) bank 832 (by decide) rfl checked832)
        (one (F:=item833) bank 833 (by decide) rfl checked833))
      (Receipt.join
        (zero bank 834 (by decide))
        (Receipt.join
          (one (F:=item835) bank 835 (by decide) rfl checked835)
          (one (F:=item836) bank 836 (by decide) rfl checked836))))

theorem part93 : Receipt bank 837 9 6601737488672 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 837 (by decide))
        (one (F:=item838) bank 838 (by decide) rfl checked838))
      (Receipt.join
        (one (F:=item839) bank 839 (by decide) rfl checked839)
        (zero bank 840 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item841) bank 841 (by decide) rfl checked841)
        (one (F:=item842) bank 842 (by decide) rfl checked842))
      (Receipt.join
        (zero bank 843 (by decide))
        (Receipt.join
          (one (F:=item844) bank 844 (by decide) rfl checked844)
          (one (F:=item845) bank 845 (by decide) rfl checked845))))

theorem part94 : Receipt bank 846 9 13297037832032 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 846 (by decide))
        (one (F:=item847) bank 847 (by decide) rfl checked847))
      (Receipt.join
        (one (F:=item848) bank 848 (by decide) rfl checked848)
        (zero bank 849 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item850) bank 850 (by decide) rfl checked850)
        (one (F:=item851) bank 851 (by decide) rfl checked851))
      (Receipt.join
        (zero bank 852 (by decide))
        (Receipt.join
          (one (F:=item853) bank 853 (by decide) rfl checked853)
          (one (F:=item854) bank 854 (by decide) rfl checked854))))

theorem part95 : Receipt bank 855 9 8396854913104 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 855 (by decide))
        (one (F:=item856) bank 856 (by decide) rfl checked856))
      (Receipt.join
        (one (F:=item857) bank 857 (by decide) rfl checked857)
        (zero bank 858 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item859) bank 859 (by decide) rfl checked859)
        (one (F:=item860) bank 860 (by decide) rfl checked860))
      (Receipt.join
        (zero bank 861 (by decide))
        (Receipt.join
          (one (F:=item862) bank 862 (by decide) rfl checked862)
          (one (F:=item863) bank 863 (by decide) rfl checked863))))

theorem part96 : Receipt bank 864 9 11746496221728 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 864 (by decide))
        (one (F:=item865) bank 865 (by decide) rfl checked865))
      (Receipt.join
        (one (F:=item866) bank 866 (by decide) rfl checked866)
        (zero bank 867 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item868) bank 868 (by decide) rfl checked868)
        (one (F:=item869) bank 869 (by decide) rfl checked869))
      (Receipt.join
        (zero bank 870 (by decide))
        (Receipt.join
          (one (F:=item871) bank 871 (by decide) rfl checked871)
          (one (F:=item872) bank 872 (by decide) rfl checked872))))

theorem part97 : Receipt bank 873 9 15269878456864 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 873 (by decide))
        (one (F:=item874) bank 874 (by decide) rfl checked874))
      (Receipt.join
        (one (F:=item875) bank 875 (by decide) rfl checked875)
        (zero bank 876 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item877) bank 877 (by decide) rfl checked877)
        (one (F:=item878) bank 878 (by decide) rfl checked878))
      (Receipt.join
        (zero bank 879 (by decide))
        (Receipt.join
          (one (F:=item880) bank 880 (by decide) rfl checked880)
          (one (F:=item881) bank 881 (by decide) rfl checked881))))

theorem part98 : Receipt bank 882 9 27835082326928 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 882 (by decide))
        (one (F:=item883) bank 883 (by decide) rfl checked883))
      (Receipt.join
        (one (F:=item884) bank 884 (by decide) rfl checked884)
        (zero bank 885 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item886) bank 886 (by decide) rfl checked886)
        (one (F:=item887) bank 887 (by decide) rfl checked887))
      (Receipt.join
        (zero bank 888 (by decide))
        (Receipt.join
          (one (F:=item889) bank 889 (by decide) rfl checked889)
          (one (F:=item890) bank 890 (by decide) rfl checked890))))

theorem part99 : Receipt bank 891 9 8019063251392 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 891 (by decide))
        (one (F:=item892) bank 892 (by decide) rfl checked892))
      (Receipt.join
        (one (F:=item893) bank 893 (by decide) rfl checked893)
        (zero bank 894 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item895) bank 895 (by decide) rfl checked895)
        (one (F:=item896) bank 896 (by decide) rfl checked896))
      (Receipt.join
        (zero bank 897 (by decide))
        (Receipt.join
          (one (F:=item898) bank 898 (by decide) rfl checked898)
          (one (F:=item899) bank 899 (by decide) rfl checked899))))

theorem part100 : Receipt bank 900 9 10918050019232 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 900 (by decide))
        (one (F:=item901) bank 901 (by decide) rfl checked901))
      (Receipt.join
        (one (F:=item902) bank 902 (by decide) rfl checked902)
        (zero bank 903 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item904) bank 904 (by decide) rfl checked904)
        (one (F:=item905) bank 905 (by decide) rfl checked905))
      (Receipt.join
        (zero bank 906 (by decide))
        (Receipt.join
          (one (F:=item907) bank 907 (by decide) rfl checked907)
          (one (F:=item908) bank 908 (by decide) rfl checked908))))

theorem part101 : Receipt bank 909 9 21206667540016 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 909 (by decide))
        (one (F:=item910) bank 910 (by decide) rfl checked910))
      (Receipt.join
        (one (F:=item911) bank 911 (by decide) rfl checked911)
        (zero bank 912 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item913) bank 913 (by decide) rfl checked913)
        (one (F:=item914) bank 914 (by decide) rfl checked914))
      (Receipt.join
        (zero bank 915 (by decide))
        (Receipt.join
          (one (F:=item916) bank 916 (by decide) rfl checked916)
          (one (F:=item917) bank 917 (by decide) rfl checked917))))

theorem part102 : Receipt bank 918 9 8930453217456 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 918 (by decide))
        (one (F:=item919) bank 919 (by decide) rfl checked919))
      (Receipt.join
        (one (F:=item920) bank 920 (by decide) rfl checked920)
        (zero bank 921 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item922) bank 922 (by decide) rfl checked922)
        (one (F:=item923) bank 923 (by decide) rfl checked923))
      (Receipt.join
        (zero bank 924 (by decide))
        (Receipt.join
          (one (F:=item925) bank 925 (by decide) rfl checked925)
          (one (F:=item926) bank 926 (by decide) rfl checked926))))

theorem part103 : Receipt bank 927 9 13418072796752 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 927 (by decide))
        (one (F:=item928) bank 928 (by decide) rfl checked928))
      (Receipt.join
        (one (F:=item929) bank 929 (by decide) rfl checked929)
        (zero bank 930 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item931) bank 931 (by decide) rfl checked931)
        (one (F:=item932) bank 932 (by decide) rfl checked932))
      (Receipt.join
        (zero bank 933 (by decide))
        (Receipt.join
          (one (F:=item934) bank 934 (by decide) rfl checked934)
          (one (F:=item935) bank 935 (by decide) rfl checked935))))

theorem part104 : Receipt bank 936 9 10350224813168 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 936 (by decide))
        (one (F:=item937) bank 937 (by decide) rfl checked937))
      (Receipt.join
        (one (F:=item938) bank 938 (by decide) rfl checked938)
        (zero bank 939 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item940) bank 940 (by decide) rfl checked940)
        (one (F:=item941) bank 941 (by decide) rfl checked941))
      (Receipt.join
        (zero bank 942 (by decide))
        (Receipt.join
          (one (F:=item943) bank 943 (by decide) rfl checked943)
          (one (F:=item944) bank 944 (by decide) rfl checked944))))

theorem part105 : Receipt bank 945 9 8869096377296 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 945 (by decide))
        (one (F:=item946) bank 946 (by decide) rfl checked946))
      (Receipt.join
        (one (F:=item947) bank 947 (by decide) rfl checked947)
        (zero bank 948 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item949) bank 949 (by decide) rfl checked949)
        (one (F:=item950) bank 950 (by decide) rfl checked950))
      (Receipt.join
        (zero bank 951 (by decide))
        (Receipt.join
          (one (F:=item952) bank 952 (by decide) rfl checked952)
          (one (F:=item953) bank 953 (by decide) rfl checked953))))

theorem part106 : Receipt bank 954 9 13118146299696 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 954 (by decide))
        (one (F:=item955) bank 955 (by decide) rfl checked955))
      (Receipt.join
        (one (F:=item956) bank 956 (by decide) rfl checked956)
        (zero bank 957 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item958) bank 958 (by decide) rfl checked958)
        (one (F:=item959) bank 959 (by decide) rfl checked959))
      (Receipt.join
        (zero bank 960 (by decide))
        (Receipt.join
          (one (F:=item961) bank 961 (by decide) rfl checked961)
          (one (F:=item962) bank 962 (by decide) rfl checked962))))

theorem part107 : Receipt bank 963 9 19268839191248 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 963 (by decide))
        (one (F:=item964) bank 964 (by decide) rfl checked964))
      (Receipt.join
        (one (F:=item965) bank 965 (by decide) rfl checked965)
        (zero bank 966 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item967) bank 967 (by decide) rfl checked967)
        (one (F:=item968) bank 968 (by decide) rfl checked968))
      (Receipt.join
        (zero bank 969 (by decide))
        (Receipt.join
          (one (F:=item970) bank 970 (by decide) rfl checked970)
          (one (F:=item971) bank 971 (by decide) rfl checked971))))

theorem part108 : Receipt bank 972 9 11162871492032 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 972 (by decide))
        (one (F:=item973) bank 973 (by decide) rfl checked973))
      (Receipt.join
        (one (F:=item974) bank 974 (by decide) rfl checked974)
        (zero bank 975 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item976) bank 976 (by decide) rfl checked976)
        (one (F:=item977) bank 977 (by decide) rfl checked977))
      (Receipt.join
        (zero bank 978 (by decide))
        (Receipt.join
          (one (F:=item979) bank 979 (by decide) rfl checked979)
          (one (F:=item980) bank 980 (by decide) rfl checked980))))

theorem part109 : Receipt bank 981 9 10489782863920 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 981 (by decide))
        (one (F:=item982) bank 982 (by decide) rfl checked982))
      (Receipt.join
        (one (F:=item983) bank 983 (by decide) rfl checked983)
        (zero bank 984 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item985) bank 985 (by decide) rfl checked985)
        (one (F:=item986) bank 986 (by decide) rfl checked986))
      (Receipt.join
        (zero bank 987 (by decide))
        (Receipt.join
          (one (F:=item988) bank 988 (by decide) rfl checked988)
          (one (F:=item989) bank 989 (by decide) rfl checked989))))

theorem part110 : Receipt bank 990 9 19525584113248 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 990 (by decide))
        (one (F:=item991) bank 991 (by decide) rfl checked991))
      (Receipt.join
        (one (F:=item992) bank 992 (by decide) rfl checked992)
        (zero bank 993 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item994) bank 994 (by decide) rfl checked994)
        (one (F:=item995) bank 995 (by decide) rfl checked995))
      (Receipt.join
        (zero bank 996 (by decide))
        (Receipt.join
          (one (F:=item997) bank 997 (by decide) rfl checked997)
          (one (F:=item998) bank 998 (by decide) rfl checked998))))

theorem part111 : Receipt bank 999 9 10361642436032 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 999 (by decide))
        (one (F:=item1000) bank 1000 (by decide) rfl checked1000))
      (Receipt.join
        (one (F:=item1001) bank 1001 (by decide) rfl checked1001)
        (zero bank 1002 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1003) bank 1003 (by decide) rfl checked1003)
        (one (F:=item1004) bank 1004 (by decide) rfl checked1004))
      (Receipt.join
        (zero bank 1005 (by decide))
        (Receipt.join
          (one (F:=item1006) bank 1006 (by decide) rfl checked1006)
          (one (F:=item1007) bank 1007 (by decide) rfl checked1007))))

theorem part112 : Receipt bank 1008 9 10923557293200 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1008 (by decide))
        (one (F:=item1009) bank 1009 (by decide) rfl checked1009))
      (Receipt.join
        (one (F:=item1010) bank 1010 (by decide) rfl checked1010)
        (zero bank 1011 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1012) bank 1012 (by decide) rfl checked1012)
        (one (F:=item1013) bank 1013 (by decide) rfl checked1013))
      (Receipt.join
        (zero bank 1014 (by decide))
        (Receipt.join
          (one (F:=item1015) bank 1015 (by decide) rfl checked1015)
          (one (F:=item1016) bank 1016 (by decide) rfl checked1016))))

theorem part113 : Receipt bank 1017 9 8119250413888 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1017 (by decide))
        (one (F:=item1018) bank 1018 (by decide) rfl checked1018))
      (Receipt.join
        (one (F:=item1019) bank 1019 (by decide) rfl checked1019)
        (zero bank 1020 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1021) bank 1021 (by decide) rfl checked1021)
        (one (F:=item1022) bank 1022 (by decide) rfl checked1022))
      (Receipt.join
        (zero bank 1023 (by decide))
        (Receipt.join
          (one (F:=item1024) bank 1024 (by decide) rfl checked1024)
          (one (F:=item1025) bank 1025 (by decide) rfl checked1025))))

theorem part114 : Receipt bank 1026 9 9866209032352 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1026 (by decide))
        (one (F:=item1027) bank 1027 (by decide) rfl checked1027))
      (Receipt.join
        (one (F:=item1028) bank 1028 (by decide) rfl checked1028)
        (zero bank 1029 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1030) bank 1030 (by decide) rfl checked1030)
        (one (F:=item1031) bank 1031 (by decide) rfl checked1031))
      (Receipt.join
        (zero bank 1032 (by decide))
        (Receipt.join
          (one (F:=item1033) bank 1033 (by decide) rfl checked1033)
          (one (F:=item1034) bank 1034 (by decide) rfl checked1034))))

theorem part115 : Receipt bank 1035 9 14023722328176 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1035 (by decide))
        (one (F:=item1036) bank 1036 (by decide) rfl checked1036))
      (Receipt.join
        (one (F:=item1037) bank 1037 (by decide) rfl checked1037)
        (zero bank 1038 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1039) bank 1039 (by decide) rfl checked1039)
        (one (F:=item1040) bank 1040 (by decide) rfl checked1040))
      (Receipt.join
        (zero bank 1041 (by decide))
        (Receipt.join
          (one (F:=item1042) bank 1042 (by decide) rfl checked1042)
          (one (F:=item1043) bank 1043 (by decide) rfl checked1043))))

theorem part116 : Receipt bank 1044 9 13167401706080 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1044 (by decide))
        (one (F:=item1045) bank 1045 (by decide) rfl checked1045))
      (Receipt.join
        (one (F:=item1046) bank 1046 (by decide) rfl checked1046)
        (zero bank 1047 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1048) bank 1048 (by decide) rfl checked1048)
        (one (F:=item1049) bank 1049 (by decide) rfl checked1049))
      (Receipt.join
        (zero bank 1050 (by decide))
        (Receipt.join
          (one (F:=item1051) bank 1051 (by decide) rfl checked1051)
          (one (F:=item1052) bank 1052 (by decide) rfl checked1052))))

theorem part117 : Receipt bank 1053 9 8048811445056 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1053 (by decide))
        (one (F:=item1054) bank 1054 (by decide) rfl checked1054))
      (Receipt.join
        (one (F:=item1055) bank 1055 (by decide) rfl checked1055)
        (zero bank 1056 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1057) bank 1057 (by decide) rfl checked1057)
        (one (F:=item1058) bank 1058 (by decide) rfl checked1058))
      (Receipt.join
        (zero bank 1059 (by decide))
        (Receipt.join
          (one (F:=item1060) bank 1060 (by decide) rfl checked1060)
          (one (F:=item1061) bank 1061 (by decide) rfl checked1061))))

theorem part118 : Receipt bank 1062 9 13663496832224 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1062 (by decide))
        (one (F:=item1063) bank 1063 (by decide) rfl checked1063))
      (Receipt.join
        (one (F:=item1064) bank 1064 (by decide) rfl checked1064)
        (zero bank 1065 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1066) bank 1066 (by decide) rfl checked1066)
        (one (F:=item1067) bank 1067 (by decide) rfl checked1067))
      (Receipt.join
        (zero bank 1068 (by decide))
        (Receipt.join
          (one (F:=item1069) bank 1069 (by decide) rfl checked1069)
          (one (F:=item1070) bank 1070 (by decide) rfl checked1070))))

theorem part119 : Receipt bank 1071 9 21546264748176 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1071 (by decide))
        (one (F:=item1072) bank 1072 (by decide) rfl checked1072))
      (Receipt.join
        (one (F:=item1073) bank 1073 (by decide) rfl checked1073)
        (zero bank 1074 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1075) bank 1075 (by decide) rfl checked1075)
        (one (F:=item1076) bank 1076 (by decide) rfl checked1076))
      (Receipt.join
        (zero bank 1077 (by decide))
        (Receipt.join
          (one (F:=item1078) bank 1078 (by decide) rfl checked1078)
          (one (F:=item1079) bank 1079 (by decide) rfl checked1079))))

theorem part120 : Receipt bank 1080 9 8911229452128 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1080 (by decide))
        (one (F:=item1081) bank 1081 (by decide) rfl checked1081))
      (Receipt.join
        (one (F:=item1082) bank 1082 (by decide) rfl checked1082)
        (zero bank 1083 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1084) bank 1084 (by decide) rfl checked1084)
        (one (F:=item1085) bank 1085 (by decide) rfl checked1085))
      (Receipt.join
        (zero bank 1086 (by decide))
        (Receipt.join
          (one (F:=item1087) bank 1087 (by decide) rfl checked1087)
          (one (F:=item1088) bank 1088 (by decide) rfl checked1088))))

theorem part121 : Receipt bank 1089 9 28271974823024 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1089 (by decide))
        (one (F:=item1090) bank 1090 (by decide) rfl checked1090))
      (Receipt.join
        (one (F:=item1091) bank 1091 (by decide) rfl checked1091)
        (zero bank 1092 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1093) bank 1093 (by decide) rfl checked1093)
        (one (F:=item1094) bank 1094 (by decide) rfl checked1094))
      (Receipt.join
        (zero bank 1095 (by decide))
        (Receipt.join
          (one (F:=item1096) bank 1096 (by decide) rfl checked1096)
          (one (F:=item1097) bank 1097 (by decide) rfl checked1097))))

theorem part122 : Receipt bank 1098 9 9601861223264 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1098 (by decide))
        (one (F:=item1099) bank 1099 (by decide) rfl checked1099))
      (Receipt.join
        (one (F:=item1100) bank 1100 (by decide) rfl checked1100)
        (zero bank 1101 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1102) bank 1102 (by decide) rfl checked1102)
        (one (F:=item1103) bank 1103 (by decide) rfl checked1103))
      (Receipt.join
        (zero bank 1104 (by decide))
        (Receipt.join
          (one (F:=item1105) bank 1105 (by decide) rfl checked1105)
          (one (F:=item1106) bank 1106 (by decide) rfl checked1106))))

theorem part123 : Receipt bank 1107 9 8513644235440 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1107 (by decide))
        (one (F:=item1108) bank 1108 (by decide) rfl checked1108))
      (Receipt.join
        (one (F:=item1109) bank 1109 (by decide) rfl checked1109)
        (zero bank 1110 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1111) bank 1111 (by decide) rfl checked1111)
        (one (F:=item1112) bank 1112 (by decide) rfl checked1112))
      (Receipt.join
        (zero bank 1113 (by decide))
        (Receipt.join
          (one (F:=item1114) bank 1114 (by decide) rfl checked1114)
          (one (F:=item1115) bank 1115 (by decide) rfl checked1115))))

theorem part124 : Receipt bank 1116 9 11883190674880 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1116 (by decide))
        (one (F:=item1117) bank 1117 (by decide) rfl checked1117))
      (Receipt.join
        (one (F:=item1118) bank 1118 (by decide) rfl checked1118)
        (zero bank 1119 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1120) bank 1120 (by decide) rfl checked1120)
        (one (F:=item1121) bank 1121 (by decide) rfl checked1121))
      (Receipt.join
        (zero bank 1122 (by decide))
        (Receipt.join
          (one (F:=item1123) bank 1123 (by decide) rfl checked1123)
          (one (F:=item1124) bank 1124 (by decide) rfl checked1124))))

theorem part125 : Receipt bank 1125 9 13930616199408 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1125 (by decide))
        (one (F:=item1126) bank 1126 (by decide) rfl checked1126))
      (Receipt.join
        (one (F:=item1127) bank 1127 (by decide) rfl checked1127)
        (zero bank 1128 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1129) bank 1129 (by decide) rfl checked1129)
        (one (F:=item1130) bank 1130 (by decide) rfl checked1130))
      (Receipt.join
        (zero bank 1131 (by decide))
        (Receipt.join
          (one (F:=item1132) bank 1132 (by decide) rfl checked1132)
          (one (F:=item1133) bank 1133 (by decide) rfl checked1133))))

theorem part126 : Receipt bank 1134 9 10002638056608 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1134 (by decide))
        (one (F:=item1135) bank 1135 (by decide) rfl checked1135))
      (Receipt.join
        (one (F:=item1136) bank 1136 (by decide) rfl checked1136)
        (zero bank 1137 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1138) bank 1138 (by decide) rfl checked1138)
        (one (F:=item1139) bank 1139 (by decide) rfl checked1139))
      (Receipt.join
        (zero bank 1140 (by decide))
        (Receipt.join
          (one (F:=item1141) bank 1141 (by decide) rfl checked1141)
          (one (F:=item1142) bank 1142 (by decide) rfl checked1142))))

theorem part127 : Receipt bank 1143 9 13396156292352 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1143 (by decide))
        (one (F:=item1144) bank 1144 (by decide) rfl checked1144))
      (Receipt.join
        (one (F:=item1145) bank 1145 (by decide) rfl checked1145)
        (zero bank 1146 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1147) bank 1147 (by decide) rfl checked1147)
        (one (F:=item1148) bank 1148 (by decide) rfl checked1148))
      (Receipt.join
        (zero bank 1149 (by decide))
        (Receipt.join
          (one (F:=item1150) bank 1150 (by decide) rfl checked1150)
          (one (F:=item1151) bank 1151 (by decide) rfl checked1151))))

theorem part128 : Receipt bank 1152 9 16477282383480 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1152 (by decide))
        (one (F:=item1153) bank 1153 (by decide) rfl checked1153))
      (Receipt.join
        (one (F:=item1154) bank 1154 (by decide) rfl checked1154)
        (zero bank 1155 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1156) bank 1156 (by decide) rfl checked1156)
        (one (F:=item1157) bank 1157 (by decide) rfl checked1157))
      (Receipt.join
        (zero bank 1158 (by decide))
        (Receipt.join
          (one (F:=item1159) bank 1159 (by decide) rfl checked1159)
          (one (F:=item1160) bank 1160 (by decide) rfl checked1160))))

theorem part129 : Receipt bank 1161 9 10782704409104 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1161 (by decide))
        (one (F:=item1162) bank 1162 (by decide) rfl checked1162))
      (Receipt.join
        (one (F:=item1163) bank 1163 (by decide) rfl checked1163)
        (zero bank 1164 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1165) bank 1165 (by decide) rfl checked1165)
        (one (F:=item1166) bank 1166 (by decide) rfl checked1166))
      (Receipt.join
        (zero bank 1167 (by decide))
        (Receipt.join
          (one (F:=item1168) bank 1168 (by decide) rfl checked1168)
          (one (F:=item1169) bank 1169 (by decide) rfl checked1169))))

theorem part130 : Receipt bank 1170 9 15727477646896 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1170 (by decide))
        (one (F:=item1171) bank 1171 (by decide) rfl checked1171))
      (Receipt.join
        (one (F:=item1172) bank 1172 (by decide) rfl checked1172)
        (zero bank 1173 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1174) bank 1174 (by decide) rfl checked1174)
        (one (F:=item1175) bank 1175 (by decide) rfl checked1175))
      (Receipt.join
        (zero bank 1176 (by decide))
        (Receipt.join
          (one (F:=item1177) bank 1177 (by decide) rfl checked1177)
          (one (F:=item1178) bank 1178 (by decide) rfl checked1178))))

theorem part131 : Receipt bank 1179 9 9078267595904 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1179 (by decide))
        (one (F:=item1180) bank 1180 (by decide) rfl checked1180))
      (Receipt.join
        (one (F:=item1181) bank 1181 (by decide) rfl checked1181)
        (zero bank 1182 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1183) bank 1183 (by decide) rfl checked1183)
        (one (F:=item1184) bank 1184 (by decide) rfl checked1184))
      (Receipt.join
        (zero bank 1185 (by decide))
        (Receipt.join
          (one (F:=item1186) bank 1186 (by decide) rfl checked1186)
          (one (F:=item1187) bank 1187 (by decide) rfl checked1187))))

theorem part132 : Receipt bank 1188 9 10667655881792 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1188 (by decide))
        (one (F:=item1189) bank 1189 (by decide) rfl checked1189))
      (Receipt.join
        (one (F:=item1190) bank 1190 (by decide) rfl checked1190)
        (zero bank 1191 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1192) bank 1192 (by decide) rfl checked1192)
        (one (F:=item1193) bank 1193 (by decide) rfl checked1193))
      (Receipt.join
        (zero bank 1194 (by decide))
        (Receipt.join
          (one (F:=item1195) bank 1195 (by decide) rfl checked1195)
          (one (F:=item1196) bank 1196 (by decide) rfl checked1196))))

theorem part133 : Receipt bank 1197 9 10165353396224 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1197 (by decide))
        (one (F:=item1198) bank 1198 (by decide) rfl checked1198))
      (Receipt.join
        (one (F:=item1199) bank 1199 (by decide) rfl checked1199)
        (zero bank 1200 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1201) bank 1201 (by decide) rfl checked1201)
        (one (F:=item1202) bank 1202 (by decide) rfl checked1202))
      (Receipt.join
        (zero bank 1203 (by decide))
        (Receipt.join
          (one (F:=item1204) bank 1204 (by decide) rfl checked1204)
          (one (F:=item1205) bank 1205 (by decide) rfl checked1205))))

theorem part134 : Receipt bank 1206 9 16919235930336 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1206 (by decide))
        (one (F:=item1207) bank 1207 (by decide) rfl checked1207))
      (Receipt.join
        (one (F:=item1208) bank 1208 (by decide) rfl checked1208)
        (zero bank 1209 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1210) bank 1210 (by decide) rfl checked1210)
        (one (F:=item1211) bank 1211 (by decide) rfl checked1211))
      (Receipt.join
        (zero bank 1212 (by decide))
        (Receipt.join
          (one (F:=item1213) bank 1213 (by decide) rfl checked1213)
          (one (F:=item1214) bank 1214 (by decide) rfl checked1214))))

theorem part135 : Receipt bank 1215 9 10078672081312 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1215 (by decide))
        (one (F:=item1216) bank 1216 (by decide) rfl checked1216))
      (Receipt.join
        (one (F:=item1217) bank 1217 (by decide) rfl checked1217)
        (zero bank 1218 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1219) bank 1219 (by decide) rfl checked1219)
        (one (F:=item1220) bank 1220 (by decide) rfl checked1220))
      (Receipt.join
        (zero bank 1221 (by decide))
        (Receipt.join
          (one (F:=item1222) bank 1222 (by decide) rfl checked1222)
          (one (F:=item1223) bank 1223 (by decide) rfl checked1223))))

theorem part136 : Receipt bank 1224 9 11590450266624 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1224 (by decide))
        (one (F:=item1225) bank 1225 (by decide) rfl checked1225))
      (Receipt.join
        (one (F:=item1226) bank 1226 (by decide) rfl checked1226)
        (zero bank 1227 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1228) bank 1228 (by decide) rfl checked1228)
        (one (F:=item1229) bank 1229 (by decide) rfl checked1229))
      (Receipt.join
        (zero bank 1230 (by decide))
        (Receipt.join
          (one (F:=item1231) bank 1231 (by decide) rfl checked1231)
          (one (F:=item1232) bank 1232 (by decide) rfl checked1232))))

theorem part137 : Receipt bank 1233 9 13326651083912 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1233 (by decide))
        (one (F:=item1234) bank 1234 (by decide) rfl checked1234))
      (Receipt.join
        (one (F:=item1235) bank 1235 (by decide) rfl checked1235)
        (zero bank 1236 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1237) bank 1237 (by decide) rfl checked1237)
        (one (F:=item1238) bank 1238 (by decide) rfl checked1238))
      (Receipt.join
        (zero bank 1239 (by decide))
        (Receipt.join
          (one (F:=item1240) bank 1240 (by decide) rfl checked1240)
          (one (F:=item1241) bank 1241 (by decide) rfl checked1241))))

theorem part138 : Receipt bank 1242 9 7404267119440 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1242 (by decide))
        (one (F:=item1243) bank 1243 (by decide) rfl checked1243))
      (Receipt.join
        (one (F:=item1244) bank 1244 (by decide) rfl checked1244)
        (zero bank 1245 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1246) bank 1246 (by decide) rfl checked1246)
        (one (F:=item1247) bank 1247 (by decide) rfl checked1247))
      (Receipt.join
        (zero bank 1248 (by decide))
        (Receipt.join
          (one (F:=item1249) bank 1249 (by decide) rfl checked1249)
          (one (F:=item1250) bank 1250 (by decide) rfl checked1250))))

theorem part139 : Receipt bank 1251 9 12844578701408 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1251 (by decide))
        (one (F:=item1252) bank 1252 (by decide) rfl checked1252))
      (Receipt.join
        (one (F:=item1253) bank 1253 (by decide) rfl checked1253)
        (zero bank 1254 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1255) bank 1255 (by decide) rfl checked1255)
        (one (F:=item1256) bank 1256 (by decide) rfl checked1256))
      (Receipt.join
        (zero bank 1257 (by decide))
        (Receipt.join
          (one (F:=item1258) bank 1258 (by decide) rfl checked1258)
          (one (F:=item1259) bank 1259 (by decide) rfl checked1259))))

theorem part140 : Receipt bank 1260 9 8710520498112 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1260 (by decide))
        (one (F:=item1261) bank 1261 (by decide) rfl checked1261))
      (Receipt.join
        (one (F:=item1262) bank 1262 (by decide) rfl checked1262)
        (zero bank 1263 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1264) bank 1264 (by decide) rfl checked1264)
        (one (F:=item1265) bank 1265 (by decide) rfl checked1265))
      (Receipt.join
        (zero bank 1266 (by decide))
        (Receipt.join
          (one (F:=item1267) bank 1267 (by decide) rfl checked1267)
          (one (F:=item1268) bank 1268 (by decide) rfl checked1268))))

theorem part141 : Receipt bank 1269 9 11320204481296 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1269 (by decide))
        (one (F:=item1270) bank 1270 (by decide) rfl checked1270))
      (Receipt.join
        (one (F:=item1271) bank 1271 (by decide) rfl checked1271)
        (zero bank 1272 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1273) bank 1273 (by decide) rfl checked1273)
        (one (F:=item1274) bank 1274 (by decide) rfl checked1274))
      (Receipt.join
        (zero bank 1275 (by decide))
        (Receipt.join
          (one (F:=item1276) bank 1276 (by decide) rfl checked1276)
          (one (F:=item1277) bank 1277 (by decide) rfl checked1277))))

theorem part142 : Receipt bank 1278 9 11707874971408 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1278 (by decide))
        (one (F:=item1279) bank 1279 (by decide) rfl checked1279))
      (Receipt.join
        (one (F:=item1280) bank 1280 (by decide) rfl checked1280)
        (zero bank 1281 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1282) bank 1282 (by decide) rfl checked1282)
        (one (F:=item1283) bank 1283 (by decide) rfl checked1283))
      (Receipt.join
        (zero bank 1284 (by decide))
        (Receipt.join
          (one (F:=item1285) bank 1285 (by decide) rfl checked1285)
          (one (F:=item1286) bank 1286 (by decide) rfl checked1286))))

theorem part143 : Receipt bank 1287 9 14408420592976 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1287 (by decide))
        (one (F:=item1288) bank 1288 (by decide) rfl checked1288))
      (Receipt.join
        (one (F:=item1289) bank 1289 (by decide) rfl checked1289)
        (zero bank 1290 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1291) bank 1291 (by decide) rfl checked1291)
        (one (F:=item1292) bank 1292 (by decide) rfl checked1292))
      (Receipt.join
        (zero bank 1293 (by decide))
        (Receipt.join
          (one (F:=item1294) bank 1294 (by decide) rfl checked1294)
          (one (F:=item1295) bank 1295 (by decide) rfl checked1295))))

theorem part144 : Receipt bank 1296 9 8450761338336 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1296 (by decide))
        (one (F:=item1297) bank 1297 (by decide) rfl checked1297))
      (Receipt.join
        (one (F:=item1298) bank 1298 (by decide) rfl checked1298)
        (zero bank 1299 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1300) bank 1300 (by decide) rfl checked1300)
        (one (F:=item1301) bank 1301 (by decide) rfl checked1301))
      (Receipt.join
        (zero bank 1302 (by decide))
        (Receipt.join
          (one (F:=item1303) bank 1303 (by decide) rfl checked1303)
          (one (F:=item1304) bank 1304 (by decide) rfl checked1304))))

theorem part145 : Receipt bank 1305 9 10170545134848 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1305 (by decide))
        (one (F:=item1306) bank 1306 (by decide) rfl checked1306))
      (Receipt.join
        (one (F:=item1307) bank 1307 (by decide) rfl checked1307)
        (zero bank 1308 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1309) bank 1309 (by decide) rfl checked1309)
        (one (F:=item1310) bank 1310 (by decide) rfl checked1310))
      (Receipt.join
        (zero bank 1311 (by decide))
        (Receipt.join
          (one (F:=item1312) bank 1312 (by decide) rfl checked1312)
          (one (F:=item1313) bank 1313 (by decide) rfl checked1313))))

theorem part146 : Receipt bank 1314 9 21613581623152 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1314 (by decide))
        (one (F:=item1315) bank 1315 (by decide) rfl checked1315))
      (Receipt.join
        (one (F:=item1316) bank 1316 (by decide) rfl checked1316)
        (zero bank 1317 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1318) bank 1318 (by decide) rfl checked1318)
        (one (F:=item1319) bank 1319 (by decide) rfl checked1319))
      (Receipt.join
        (zero bank 1320 (by decide))
        (Receipt.join
          (one (F:=item1321) bank 1321 (by decide) rfl checked1321)
          (one (F:=item1322) bank 1322 (by decide) rfl checked1322))))

theorem part147 : Receipt bank 1323 9 8188537019424 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1323 (by decide))
        (one (F:=item1324) bank 1324 (by decide) rfl checked1324))
      (Receipt.join
        (one (F:=item1325) bank 1325 (by decide) rfl checked1325)
        (zero bank 1326 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1327) bank 1327 (by decide) rfl checked1327)
        (one (F:=item1328) bank 1328 (by decide) rfl checked1328))
      (Receipt.join
        (zero bank 1329 (by decide))
        (Receipt.join
          (one (F:=item1330) bank 1330 (by decide) rfl checked1330)
          (one (F:=item1331) bank 1331 (by decide) rfl checked1331))))

theorem part148 : Receipt bank 1332 9 18115369773184 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1332 (by decide))
        (one (F:=item1333) bank 1333 (by decide) rfl checked1333))
      (Receipt.join
        (one (F:=item1334) bank 1334 (by decide) rfl checked1334)
        (zero bank 1335 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1336) bank 1336 (by decide) rfl checked1336)
        (one (F:=item1337) bank 1337 (by decide) rfl checked1337))
      (Receipt.join
        (zero bank 1338 (by decide))
        (Receipt.join
          (one (F:=item1339) bank 1339 (by decide) rfl checked1339)
          (one (F:=item1340) bank 1340 (by decide) rfl checked1340))))

theorem part149 : Receipt bank 1341 9 8178086086544 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1341 (by decide))
        (one (F:=item1342) bank 1342 (by decide) rfl checked1342))
      (Receipt.join
        (one (F:=item1343) bank 1343 (by decide) rfl checked1343)
        (zero bank 1344 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1345) bank 1345 (by decide) rfl checked1345)
        (one (F:=item1346) bank 1346 (by decide) rfl checked1346))
      (Receipt.join
        (zero bank 1347 (by decide))
        (Receipt.join
          (one (F:=item1348) bank 1348 (by decide) rfl checked1348)
          (one (F:=item1349) bank 1349 (by decide) rfl checked1349))))

theorem part150 : Receipt bank 1350 9 9872033524528 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1350 (by decide))
        (one (F:=item1351) bank 1351 (by decide) rfl checked1351))
      (Receipt.join
        (one (F:=item1352) bank 1352 (by decide) rfl checked1352)
        (zero bank 1353 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1354) bank 1354 (by decide) rfl checked1354)
        (one (F:=item1355) bank 1355 (by decide) rfl checked1355))
      (Receipt.join
        (zero bank 1356 (by decide))
        (Receipt.join
          (one (F:=item1357) bank 1357 (by decide) rfl checked1357)
          (one (F:=item1358) bank 1358 (by decide) rfl checked1358))))

theorem part151 : Receipt bank 1359 9 26678901398016 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1359 (by decide))
        (one (F:=item1360) bank 1360 (by decide) rfl checked1360))
      (Receipt.join
        (one (F:=item1361) bank 1361 (by decide) rfl checked1361)
        (zero bank 1362 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1363) bank 1363 (by decide) rfl checked1363)
        (one (F:=item1364) bank 1364 (by decide) rfl checked1364))
      (Receipt.join
        (zero bank 1365 (by decide))
        (Receipt.join
          (one (F:=item1366) bank 1366 (by decide) rfl checked1366)
          (one (F:=item1367) bank 1367 (by decide) rfl checked1367))))

theorem part152 : Receipt bank 1368 9 16144818733376 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1368 (by decide))
        (one (F:=item1369) bank 1369 (by decide) rfl checked1369))
      (Receipt.join
        (one (F:=item1370) bank 1370 (by decide) rfl checked1370)
        (zero bank 1371 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1372) bank 1372 (by decide) rfl checked1372)
        (one (F:=item1373) bank 1373 (by decide) rfl checked1373))
      (Receipt.join
        (zero bank 1374 (by decide))
        (Receipt.join
          (one (F:=item1375) bank 1375 (by decide) rfl checked1375)
          (one (F:=item1376) bank 1376 (by decide) rfl checked1376))))

theorem part153 : Receipt bank 1377 9 11656731669216 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1377 (by decide))
        (one (F:=item1378) bank 1378 (by decide) rfl checked1378))
      (Receipt.join
        (one (F:=item1379) bank 1379 (by decide) rfl checked1379)
        (zero bank 1380 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1381) bank 1381 (by decide) rfl checked1381)
        (one (F:=item1382) bank 1382 (by decide) rfl checked1382))
      (Receipt.join
        (zero bank 1383 (by decide))
        (Receipt.join
          (one (F:=item1384) bank 1384 (by decide) rfl checked1384)
          (one (F:=item1385) bank 1385 (by decide) rfl checked1385))))

theorem part154 : Receipt bank 1386 9 12928553102240 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1386 (by decide))
        (one (F:=item1387) bank 1387 (by decide) rfl checked1387))
      (Receipt.join
        (one (F:=item1388) bank 1388 (by decide) rfl checked1388)
        (zero bank 1389 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1390) bank 1390 (by decide) rfl checked1390)
        (one (F:=item1391) bank 1391 (by decide) rfl checked1391))
      (Receipt.join
        (zero bank 1392 (by decide))
        (Receipt.join
          (one (F:=item1393) bank 1393 (by decide) rfl checked1393)
          (one (F:=item1394) bank 1394 (by decide) rfl checked1394))))

theorem part155 : Receipt bank 1395 9 21503253917392 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1395 (by decide))
        (one (F:=item1396) bank 1396 (by decide) rfl checked1396))
      (Receipt.join
        (one (F:=item1397) bank 1397 (by decide) rfl checked1397)
        (zero bank 1398 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1399) bank 1399 (by decide) rfl checked1399)
        (one (F:=item1400) bank 1400 (by decide) rfl checked1400))
      (Receipt.join
        (zero bank 1401 (by decide))
        (Receipt.join
          (one (F:=item1402) bank 1402 (by decide) rfl checked1402)
          (one (F:=item1403) bank 1403 (by decide) rfl checked1403))))

theorem part156 : Receipt bank 1404 9 7904889878768 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1404 (by decide))
        (one (F:=item1405) bank 1405 (by decide) rfl checked1405))
      (Receipt.join
        (one (F:=item1406) bank 1406 (by decide) rfl checked1406)
        (zero bank 1407 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1408) bank 1408 (by decide) rfl checked1408)
        (one (F:=item1409) bank 1409 (by decide) rfl checked1409))
      (Receipt.join
        (zero bank 1410 (by decide))
        (Receipt.join
          (one (F:=item1411) bank 1411 (by decide) rfl checked1411)
          (one (F:=item1412) bank 1412 (by decide) rfl checked1412))))

theorem part157 : Receipt bank 1413 9 12592730826784 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1413 (by decide))
        (one (F:=item1414) bank 1414 (by decide) rfl checked1414))
      (Receipt.join
        (one (F:=item1415) bank 1415 (by decide) rfl checked1415)
        (zero bank 1416 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1417) bank 1417 (by decide) rfl checked1417)
        (one (F:=item1418) bank 1418 (by decide) rfl checked1418))
      (Receipt.join
        (zero bank 1419 (by decide))
        (Receipt.join
          (one (F:=item1420) bank 1420 (by decide) rfl checked1420)
          (one (F:=item1421) bank 1421 (by decide) rfl checked1421))))

theorem part158 : Receipt bank 1422 9 8998885419232 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1422 (by decide))
        (one (F:=item1423) bank 1423 (by decide) rfl checked1423))
      (Receipt.join
        (one (F:=item1424) bank 1424 (by decide) rfl checked1424)
        (zero bank 1425 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1426) bank 1426 (by decide) rfl checked1426)
        (one (F:=item1427) bank 1427 (by decide) rfl checked1427))
      (Receipt.join
        (zero bank 1428 (by decide))
        (Receipt.join
          (one (F:=item1429) bank 1429 (by decide) rfl checked1429)
          (one (F:=item1430) bank 1430 (by decide) rfl checked1430))))

theorem part159 : Receipt bank 1431 9 12516264985872 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1431 (by decide))
        (one (F:=item1432) bank 1432 (by decide) rfl checked1432))
      (Receipt.join
        (one (F:=item1433) bank 1433 (by decide) rfl checked1433)
        (zero bank 1434 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1435) bank 1435 (by decide) rfl checked1435)
        (one (F:=item1436) bank 1436 (by decide) rfl checked1436))
      (Receipt.join
        (zero bank 1437 (by decide))
        (Receipt.join
          (one (F:=item1438) bank 1438 (by decide) rfl checked1438)
          (one (F:=item1439) bank 1439 (by decide) rfl checked1439))))

theorem part160 : Receipt bank 1440 9 14585147376704 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1440 (by decide))
        (one (F:=item1441) bank 1441 (by decide) rfl checked1441))
      (Receipt.join
        (one (F:=item1442) bank 1442 (by decide) rfl checked1442)
        (zero bank 1443 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1444) bank 1444 (by decide) rfl checked1444)
        (one (F:=item1445) bank 1445 (by decide) rfl checked1445))
      (Receipt.join
        (zero bank 1446 (by decide))
        (Receipt.join
          (one (F:=item1447) bank 1447 (by decide) rfl checked1447)
          (one (F:=item1448) bank 1448 (by decide) rfl checked1448))))

theorem part161 : Receipt bank 1449 9 29032693420456 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1449 (by decide))
        (one (F:=item1450) bank 1450 (by decide) rfl checked1450))
      (Receipt.join
        (one (F:=item1451) bank 1451 (by decide) rfl checked1451)
        (zero bank 1452 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1453) bank 1453 (by decide) rfl checked1453)
        (one (F:=item1454) bank 1454 (by decide) rfl checked1454))
      (Receipt.join
        (zero bank 1455 (by decide))
        (Receipt.join
          (one (F:=item1456) bank 1456 (by decide) rfl checked1456)
          (one (F:=item1457) bank 1457 (by decide) rfl checked1457))))

theorem part162 : Receipt bank 1458 9 11210579403744 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1458 (by decide))
        (one (F:=item1459) bank 1459 (by decide) rfl checked1459))
      (Receipt.join
        (one (F:=item1460) bank 1460 (by decide) rfl checked1460)
        (zero bank 1461 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1462) bank 1462 (by decide) rfl checked1462)
        (one (F:=item1463) bank 1463 (by decide) rfl checked1463))
      (Receipt.join
        (zero bank 1464 (by decide))
        (Receipt.join
          (one (F:=item1465) bank 1465 (by decide) rfl checked1465)
          (one (F:=item1466) bank 1466 (by decide) rfl checked1466))))

theorem part163 : Receipt bank 1467 9 9809360764112 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1467 (by decide))
        (one (F:=item1468) bank 1468 (by decide) rfl checked1468))
      (Receipt.join
        (one (F:=item1469) bank 1469 (by decide) rfl checked1469)
        (zero bank 1470 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1471) bank 1471 (by decide) rfl checked1471)
        (one (F:=item1472) bank 1472 (by decide) rfl checked1472))
      (Receipt.join
        (zero bank 1473 (by decide))
        (Receipt.join
          (one (F:=item1474) bank 1474 (by decide) rfl checked1474)
          (one (F:=item1475) bank 1475 (by decide) rfl checked1475))))

theorem part164 : Receipt bank 1476 9 11928229501432 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1476 (by decide))
        (one (F:=item1477) bank 1477 (by decide) rfl checked1477))
      (Receipt.join
        (one (F:=item1478) bank 1478 (by decide) rfl checked1478)
        (zero bank 1479 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1480) bank 1480 (by decide) rfl checked1480)
        (one (F:=item1481) bank 1481 (by decide) rfl checked1481))
      (Receipt.join
        (zero bank 1482 (by decide))
        (Receipt.join
          (one (F:=item1483) bank 1483 (by decide) rfl checked1483)
          (one (F:=item1484) bank 1484 (by decide) rfl checked1484))))

theorem part165 : Receipt bank 1485 9 9306826733632 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1485 (by decide))
        (one (F:=item1486) bank 1486 (by decide) rfl checked1486))
      (Receipt.join
        (one (F:=item1487) bank 1487 (by decide) rfl checked1487)
        (zero bank 1488 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1489) bank 1489 (by decide) rfl checked1489)
        (one (F:=item1490) bank 1490 (by decide) rfl checked1490))
      (Receipt.join
        (zero bank 1491 (by decide))
        (Receipt.join
          (one (F:=item1492) bank 1492 (by decide) rfl checked1492)
          (one (F:=item1493) bank 1493 (by decide) rfl checked1493))))

theorem part166 : Receipt bank 1494 9 12144627223536 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1494 (by decide))
        (one (F:=item1495) bank 1495 (by decide) rfl checked1495))
      (Receipt.join
        (one (F:=item1496) bank 1496 (by decide) rfl checked1496)
        (zero bank 1497 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1498) bank 1498 (by decide) rfl checked1498)
        (one (F:=item1499) bank 1499 (by decide) rfl checked1499))
      (Receipt.join
        (zero bank 1500 (by decide))
        (Receipt.join
          (one (F:=item1501) bank 1501 (by decide) rfl checked1501)
          (one (F:=item1502) bank 1502 (by decide) rfl checked1502))))

theorem part167 : Receipt bank 1503 9 7634173232048 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1503 (by decide))
        (one (F:=item1504) bank 1504 (by decide) rfl checked1504))
      (Receipt.join
        (one (F:=item1505) bank 1505 (by decide) rfl checked1505)
        (zero bank 1506 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1507) bank 1507 (by decide) rfl checked1507)
        (one (F:=item1508) bank 1508 (by decide) rfl checked1508))
      (Receipt.join
        (zero bank 1509 (by decide))
        (Receipt.join
          (one (F:=item1510) bank 1510 (by decide) rfl checked1510)
          (one (F:=item1511) bank 1511 (by decide) rfl checked1511))))

theorem part168 : Receipt bank 1512 9 8108091804208 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1512 (by decide))
        (one (F:=item1513) bank 1513 (by decide) rfl checked1513))
      (Receipt.join
        (one (F:=item1514) bank 1514 (by decide) rfl checked1514)
        (zero bank 1515 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1516) bank 1516 (by decide) rfl checked1516)
        (one (F:=item1517) bank 1517 (by decide) rfl checked1517))
      (Receipt.join
        (zero bank 1518 (by decide))
        (Receipt.join
          (one (F:=item1519) bank 1519 (by decide) rfl checked1519)
          (one (F:=item1520) bank 1520 (by decide) rfl checked1520))))

theorem part169 : Receipt bank 1521 9 11037439398512 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1521 (by decide))
        (one (F:=item1522) bank 1522 (by decide) rfl checked1522))
      (Receipt.join
        (one (F:=item1523) bank 1523 (by decide) rfl checked1523)
        (zero bank 1524 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1525) bank 1525 (by decide) rfl checked1525)
        (one (F:=item1526) bank 1526 (by decide) rfl checked1526))
      (Receipt.join
        (zero bank 1527 (by decide))
        (Receipt.join
          (one (F:=item1528) bank 1528 (by decide) rfl checked1528)
          (one (F:=item1529) bank 1529 (by decide) rfl checked1529))))

theorem part170 : Receipt bank 1530 9 10648167591840 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1530 (by decide))
        (one (F:=item1531) bank 1531 (by decide) rfl checked1531))
      (Receipt.join
        (one (F:=item1532) bank 1532 (by decide) rfl checked1532)
        (zero bank 1533 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1534) bank 1534 (by decide) rfl checked1534)
        (one (F:=item1535) bank 1535 (by decide) rfl checked1535))
      (Receipt.join
        (zero bank 1536 (by decide))
        (Receipt.join
          (one (F:=item1537) bank 1537 (by decide) rfl checked1537)
          (one (F:=item1538) bank 1538 (by decide) rfl checked1538))))

theorem part171 : Receipt bank 1539 9 9154818300352 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1539 (by decide))
        (one (F:=item1540) bank 1540 (by decide) rfl checked1540))
      (Receipt.join
        (one (F:=item1541) bank 1541 (by decide) rfl checked1541)
        (zero bank 1542 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1543) bank 1543 (by decide) rfl checked1543)
        (one (F:=item1544) bank 1544 (by decide) rfl checked1544))
      (Receipt.join
        (zero bank 1545 (by decide))
        (Receipt.join
          (one (F:=item1546) bank 1546 (by decide) rfl checked1546)
          (one (F:=item1547) bank 1547 (by decide) rfl checked1547))))

theorem part172 : Receipt bank 1548 9 16087529485680 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1548 (by decide))
        (one (F:=item1549) bank 1549 (by decide) rfl checked1549))
      (Receipt.join
        (one (F:=item1550) bank 1550 (by decide) rfl checked1550)
        (zero bank 1551 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1552) bank 1552 (by decide) rfl checked1552)
        (one (F:=item1553) bank 1553 (by decide) rfl checked1553))
      (Receipt.join
        (zero bank 1554 (by decide))
        (Receipt.join
          (one (F:=item1555) bank 1555 (by decide) rfl checked1555)
          (one (F:=item1556) bank 1556 (by decide) rfl checked1556))))

theorem part173 : Receipt bank 1557 9 15762170240096 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1557 (by decide))
        (one (F:=item1558) bank 1558 (by decide) rfl checked1558))
      (Receipt.join
        (one (F:=item1559) bank 1559 (by decide) rfl checked1559)
        (zero bank 1560 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1561) bank 1561 (by decide) rfl checked1561)
        (one (F:=item1562) bank 1562 (by decide) rfl checked1562))
      (Receipt.join
        (zero bank 1563 (by decide))
        (Receipt.join
          (one (F:=item1564) bank 1564 (by decide) rfl checked1564)
          (one (F:=item1565) bank 1565 (by decide) rfl checked1565))))

theorem part174 : Receipt bank 1566 9 8077359274480 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1566 (by decide))
        (one (F:=item1567) bank 1567 (by decide) rfl checked1567))
      (Receipt.join
        (one (F:=item1568) bank 1568 (by decide) rfl checked1568)
        (zero bank 1569 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1570) bank 1570 (by decide) rfl checked1570)
        (one (F:=item1571) bank 1571 (by decide) rfl checked1571))
      (Receipt.join
        (zero bank 1572 (by decide))
        (Receipt.join
          (one (F:=item1573) bank 1573 (by decide) rfl checked1573)
          (one (F:=item1574) bank 1574 (by decide) rfl checked1574))))

theorem part175 : Receipt bank 1575 9 14581972459120 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1575 (by decide))
        (one (F:=item1576) bank 1576 (by decide) rfl checked1576))
      (Receipt.join
        (one (F:=item1577) bank 1577 (by decide) rfl checked1577)
        (zero bank 1578 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1579) bank 1579 (by decide) rfl checked1579)
        (one (F:=item1580) bank 1580 (by decide) rfl checked1580))
      (Receipt.join
        (zero bank 1581 (by decide))
        (Receipt.join
          (one (F:=item1582) bank 1582 (by decide) rfl checked1582)
          (one (F:=item1583) bank 1583 (by decide) rfl checked1583))))

theorem part176 : Receipt bank 1584 9 9458537014192 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1584 (by decide))
        (one (F:=item1585) bank 1585 (by decide) rfl checked1585))
      (Receipt.join
        (one (F:=item1586) bank 1586 (by decide) rfl checked1586)
        (zero bank 1587 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1588) bank 1588 (by decide) rfl checked1588)
        (one (F:=item1589) bank 1589 (by decide) rfl checked1589))
      (Receipt.join
        (zero bank 1590 (by decide))
        (Receipt.join
          (one (F:=item1591) bank 1591 (by decide) rfl checked1591)
          (one (F:=item1592) bank 1592 (by decide) rfl checked1592))))

theorem part177 : Receipt bank 1593 9 11690671888976 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1593 (by decide))
        (one (F:=item1594) bank 1594 (by decide) rfl checked1594))
      (Receipt.join
        (one (F:=item1595) bank 1595 (by decide) rfl checked1595)
        (zero bank 1596 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1597) bank 1597 (by decide) rfl checked1597)
        (one (F:=item1598) bank 1598 (by decide) rfl checked1598))
      (Receipt.join
        (zero bank 1599 (by decide))
        (Receipt.join
          (one (F:=item1600) bank 1600 (by decide) rfl checked1600)
          (one (F:=item1601) bank 1601 (by decide) rfl checked1601))))

theorem part178 : Receipt bank 1602 9 15954202367424 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1602 (by decide))
        (one (F:=item1603) bank 1603 (by decide) rfl checked1603))
      (Receipt.join
        (one (F:=item1604) bank 1604 (by decide) rfl checked1604)
        (zero bank 1605 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1606) bank 1606 (by decide) rfl checked1606)
        (one (F:=item1607) bank 1607 (by decide) rfl checked1607))
      (Receipt.join
        (zero bank 1608 (by decide))
        (Receipt.join
          (one (F:=item1609) bank 1609 (by decide) rfl checked1609)
          (one (F:=item1610) bank 1610 (by decide) rfl checked1610))))

theorem part179 : Receipt bank 1611 9 21361148294240 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1611 (by decide))
        (one (F:=item1612) bank 1612 (by decide) rfl checked1612))
      (Receipt.join
        (one (F:=item1613) bank 1613 (by decide) rfl checked1613)
        (zero bank 1614 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1615) bank 1615 (by decide) rfl checked1615)
        (one (F:=item1616) bank 1616 (by decide) rfl checked1616))
      (Receipt.join
        (zero bank 1617 (by decide))
        (Receipt.join
          (one (F:=item1618) bank 1618 (by decide) rfl checked1618)
          (one (F:=item1619) bank 1619 (by decide) rfl checked1619))))

theorem part180 : Receipt bank 1620 9 10193942520816 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1620 (by decide))
        (one (F:=item1621) bank 1621 (by decide) rfl checked1621))
      (Receipt.join
        (one (F:=item1622) bank 1622 (by decide) rfl checked1622)
        (zero bank 1623 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1624) bank 1624 (by decide) rfl checked1624)
        (one (F:=item1625) bank 1625 (by decide) rfl checked1625))
      (Receipt.join
        (zero bank 1626 (by decide))
        (Receipt.join
          (one (F:=item1627) bank 1627 (by decide) rfl checked1627)
          (one (F:=item1628) bank 1628 (by decide) rfl checked1628))))

theorem part181 : Receipt bank 1629 9 15875043067392 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1629 (by decide))
        (one (F:=item1630) bank 1630 (by decide) rfl checked1630))
      (Receipt.join
        (one (F:=item1631) bank 1631 (by decide) rfl checked1631)
        (zero bank 1632 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1633) bank 1633 (by decide) rfl checked1633)
        (one (F:=item1634) bank 1634 (by decide) rfl checked1634))
      (Receipt.join
        (zero bank 1635 (by decide))
        (Receipt.join
          (one (F:=item1636) bank 1636 (by decide) rfl checked1636)
          (one (F:=item1637) bank 1637 (by decide) rfl checked1637))))

theorem part182 : Receipt bank 1638 9 28219032774616 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1638 (by decide))
        (one (F:=item1639) bank 1639 (by decide) rfl checked1639))
      (Receipt.join
        (one (F:=item1640) bank 1640 (by decide) rfl checked1640)
        (zero bank 1641 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1642) bank 1642 (by decide) rfl checked1642)
        (one (F:=item1643) bank 1643 (by decide) rfl checked1643))
      (Receipt.join
        (zero bank 1644 (by decide))
        (Receipt.join
          (one (F:=item1645) bank 1645 (by decide) rfl checked1645)
          (one (F:=item1646) bank 1646 (by decide) rfl checked1646))))

theorem part183 : Receipt bank 1647 9 7097593579696 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1647 (by decide))
        (one (F:=item1648) bank 1648 (by decide) rfl checked1648))
      (Receipt.join
        (one (F:=item1649) bank 1649 (by decide) rfl checked1649)
        (zero bank 1650 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1651) bank 1651 (by decide) rfl checked1651)
        (one (F:=item1652) bank 1652 (by decide) rfl checked1652))
      (Receipt.join
        (zero bank 1653 (by decide))
        (Receipt.join
          (one (F:=item1654) bank 1654 (by decide) rfl checked1654)
          (one (F:=item1655) bank 1655 (by decide) rfl checked1655))))

theorem part184 : Receipt bank 1656 9 15785163570768 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1656 (by decide))
        (one (F:=item1657) bank 1657 (by decide) rfl checked1657))
      (Receipt.join
        (one (F:=item1658) bank 1658 (by decide) rfl checked1658)
        (zero bank 1659 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1660) bank 1660 (by decide) rfl checked1660)
        (one (F:=item1661) bank 1661 (by decide) rfl checked1661))
      (Receipt.join
        (zero bank 1662 (by decide))
        (Receipt.join
          (one (F:=item1663) bank 1663 (by decide) rfl checked1663)
          (one (F:=item1664) bank 1664 (by decide) rfl checked1664))))

theorem part185 : Receipt bank 1665 9 9485010358496 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1665 (by decide))
        (one (F:=item1666) bank 1666 (by decide) rfl checked1666))
      (Receipt.join
        (one (F:=item1667) bank 1667 (by decide) rfl checked1667)
        (zero bank 1668 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1669) bank 1669 (by decide) rfl checked1669)
        (one (F:=item1670) bank 1670 (by decide) rfl checked1670))
      (Receipt.join
        (zero bank 1671 (by decide))
        (Receipt.join
          (one (F:=item1672) bank 1672 (by decide) rfl checked1672)
          (one (F:=item1673) bank 1673 (by decide) rfl checked1673))))

theorem part186 : Receipt bank 1674 9 9150063262864 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1674 (by decide))
        (one (F:=item1675) bank 1675 (by decide) rfl checked1675))
      (Receipt.join
        (one (F:=item1676) bank 1676 (by decide) rfl checked1676)
        (zero bank 1677 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1678) bank 1678 (by decide) rfl checked1678)
        (one (F:=item1679) bank 1679 (by decide) rfl checked1679))
      (Receipt.join
        (zero bank 1680 (by decide))
        (Receipt.join
          (one (F:=item1681) bank 1681 (by decide) rfl checked1681)
          (one (F:=item1682) bank 1682 (by decide) rfl checked1682))))

theorem part187 : Receipt bank 1683 9 10453198140032 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1683 (by decide))
        (one (F:=item1684) bank 1684 (by decide) rfl checked1684))
      (Receipt.join
        (one (F:=item1685) bank 1685 (by decide) rfl checked1685)
        (zero bank 1686 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1687) bank 1687 (by decide) rfl checked1687)
        (one (F:=item1688) bank 1688 (by decide) rfl checked1688))
      (Receipt.join
        (zero bank 1689 (by decide))
        (Receipt.join
          (one (F:=item1690) bank 1690 (by decide) rfl checked1690)
          (one (F:=item1691) bank 1691 (by decide) rfl checked1691))))

theorem part188 : Receipt bank 1692 9 16902613837040 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1692 (by decide))
        (one (F:=item1693) bank 1693 (by decide) rfl checked1693))
      (Receipt.join
        (one (F:=item1694) bank 1694 (by decide) rfl checked1694)
        (zero bank 1695 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1696) bank 1696 (by decide) rfl checked1696)
        (one (F:=item1697) bank 1697 (by decide) rfl checked1697))
      (Receipt.join
        (zero bank 1698 (by decide))
        (Receipt.join
          (one (F:=item1699) bank 1699 (by decide) rfl checked1699)
          (one (F:=item1700) bank 1700 (by decide) rfl checked1700))))

theorem part189 : Receipt bank 1701 9 13357711512384 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1701 (by decide))
        (one (F:=item1702) bank 1702 (by decide) rfl checked1702))
      (Receipt.join
        (one (F:=item1703) bank 1703 (by decide) rfl checked1703)
        (zero bank 1704 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1705) bank 1705 (by decide) rfl checked1705)
        (one (F:=item1706) bank 1706 (by decide) rfl checked1706))
      (Receipt.join
        (zero bank 1707 (by decide))
        (Receipt.join
          (one (F:=item1708) bank 1708 (by decide) rfl checked1708)
          (one (F:=item1709) bank 1709 (by decide) rfl checked1709))))

theorem part190 : Receipt bank 1710 9 12623686778704 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1710 (by decide))
        (one (F:=item1711) bank 1711 (by decide) rfl checked1711))
      (Receipt.join
        (one (F:=item1712) bank 1712 (by decide) rfl checked1712)
        (zero bank 1713 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1714) bank 1714 (by decide) rfl checked1714)
        (one (F:=item1715) bank 1715 (by decide) rfl checked1715))
      (Receipt.join
        (zero bank 1716 (by decide))
        (Receipt.join
          (one (F:=item1717) bank 1717 (by decide) rfl checked1717)
          (one (F:=item1718) bank 1718 (by decide) rfl checked1718))))

theorem part191 : Receipt bank 1719 9 16106398246904 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1719 (by decide))
        (one (F:=item1720) bank 1720 (by decide) rfl checked1720))
      (Receipt.join
        (one (F:=item1721) bank 1721 (by decide) rfl checked1721)
        (zero bank 1722 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1723) bank 1723 (by decide) rfl checked1723)
        (one (F:=item1724) bank 1724 (by decide) rfl checked1724))
      (Receipt.join
        (zero bank 1725 (by decide))
        (Receipt.join
          (one (F:=item1726) bank 1726 (by decide) rfl checked1726)
          (one (F:=item1727) bank 1727 (by decide) rfl checked1727))))

theorem part192 : Receipt bank 1728 9 7735359562768 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1728 (by decide))
        (one (F:=item1729) bank 1729 (by decide) rfl checked1729))
      (Receipt.join
        (one (F:=item1730) bank 1730 (by decide) rfl checked1730)
        (zero bank 1731 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1732) bank 1732 (by decide) rfl checked1732)
        (one (F:=item1733) bank 1733 (by decide) rfl checked1733))
      (Receipt.join
        (zero bank 1734 (by decide))
        (Receipt.join
          (one (F:=item1735) bank 1735 (by decide) rfl checked1735)
          (one (F:=item1736) bank 1736 (by decide) rfl checked1736))))

theorem part193 : Receipt bank 1737 9 13408617583200 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1737 (by decide))
        (one (F:=item1738) bank 1738 (by decide) rfl checked1738))
      (Receipt.join
        (one (F:=item1739) bank 1739 (by decide) rfl checked1739)
        (zero bank 1740 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1741) bank 1741 (by decide) rfl checked1741)
        (one (F:=item1742) bank 1742 (by decide) rfl checked1742))
      (Receipt.join
        (zero bank 1743 (by decide))
        (Receipt.join
          (one (F:=item1744) bank 1744 (by decide) rfl checked1744)
          (one (F:=item1745) bank 1745 (by decide) rfl checked1745))))

theorem part194 : Receipt bank 1746 9 8260271343184 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1746 (by decide))
        (one (F:=item1747) bank 1747 (by decide) rfl checked1747))
      (Receipt.join
        (one (F:=item1748) bank 1748 (by decide) rfl checked1748)
        (zero bank 1749 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1750) bank 1750 (by decide) rfl checked1750)
        (one (F:=item1751) bank 1751 (by decide) rfl checked1751))
      (Receipt.join
        (zero bank 1752 (by decide))
        (Receipt.join
          (one (F:=item1753) bank 1753 (by decide) rfl checked1753)
          (one (F:=item1754) bank 1754 (by decide) rfl checked1754))))

theorem part195 : Receipt bank 1755 9 11427370263792 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1755 (by decide))
        (one (F:=item1756) bank 1756 (by decide) rfl checked1756))
      (Receipt.join
        (one (F:=item1757) bank 1757 (by decide) rfl checked1757)
        (zero bank 1758 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1759) bank 1759 (by decide) rfl checked1759)
        (one (F:=item1760) bank 1760 (by decide) rfl checked1760))
      (Receipt.join
        (zero bank 1761 (by decide))
        (Receipt.join
          (one (F:=item1762) bank 1762 (by decide) rfl checked1762)
          (one (F:=item1763) bank 1763 (by decide) rfl checked1763))))

theorem part196 : Receipt bank 1764 9 11961554896512 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1764 (by decide))
        (one (F:=item1765) bank 1765 (by decide) rfl checked1765))
      (Receipt.join
        (one (F:=item1766) bank 1766 (by decide) rfl checked1766)
        (zero bank 1767 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1768) bank 1768 (by decide) rfl checked1768)
        (one (F:=item1769) bank 1769 (by decide) rfl checked1769))
      (Receipt.join
        (zero bank 1770 (by decide))
        (Receipt.join
          (one (F:=item1771) bank 1771 (by decide) rfl checked1771)
          (one (F:=item1772) bank 1772 (by decide) rfl checked1772))))

theorem part197 : Receipt bank 1773 9 17046459813168 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1773 (by decide))
        (one (F:=item1774) bank 1774 (by decide) rfl checked1774))
      (Receipt.join
        (one (F:=item1775) bank 1775 (by decide) rfl checked1775)
        (zero bank 1776 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1777) bank 1777 (by decide) rfl checked1777)
        (one (F:=item1778) bank 1778 (by decide) rfl checked1778))
      (Receipt.join
        (zero bank 1779 (by decide))
        (Receipt.join
          (one (F:=item1780) bank 1780 (by decide) rfl checked1780)
          (one (F:=item1781) bank 1781 (by decide) rfl checked1781))))

theorem part198 : Receipt bank 1782 9 7368353557920 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1782 (by decide))
        (one (F:=item1783) bank 1783 (by decide) rfl checked1783))
      (Receipt.join
        (one (F:=item1784) bank 1784 (by decide) rfl checked1784)
        (zero bank 1785 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1786) bank 1786 (by decide) rfl checked1786)
        (one (F:=item1787) bank 1787 (by decide) rfl checked1787))
      (Receipt.join
        (zero bank 1788 (by decide))
        (Receipt.join
          (one (F:=item1789) bank 1789 (by decide) rfl checked1789)
          (one (F:=item1790) bank 1790 (by decide) rfl checked1790))))

theorem part199 : Receipt bank 1791 9 14198391309808 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1791 (by decide))
        (one (F:=item1792) bank 1792 (by decide) rfl checked1792))
      (Receipt.join
        (one (F:=item1793) bank 1793 (by decide) rfl checked1793)
        (zero bank 1794 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1795) bank 1795 (by decide) rfl checked1795)
        (one (F:=item1796) bank 1796 (by decide) rfl checked1796))
      (Receipt.join
        (zero bank 1797 (by decide))
        (Receipt.join
          (one (F:=item1798) bank 1798 (by decide) rfl checked1798)
          (one (F:=item1799) bank 1799 (by decide) rfl checked1799))))

theorem part200 : Receipt bank 1800 9 15129422177904 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1800 (by decide))
        (one (F:=item1801) bank 1801 (by decide) rfl checked1801))
      (Receipt.join
        (one (F:=item1802) bank 1802 (by decide) rfl checked1802)
        (zero bank 1803 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1804) bank 1804 (by decide) rfl checked1804)
        (one (F:=item1805) bank 1805 (by decide) rfl checked1805))
      (Receipt.join
        (zero bank 1806 (by decide))
        (Receipt.join
          (one (F:=item1807) bank 1807 (by decide) rfl checked1807)
          (one (F:=item1808) bank 1808 (by decide) rfl checked1808))))

theorem part201 : Receipt bank 1809 9 7988923863840 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1809 (by decide))
        (one (F:=item1810) bank 1810 (by decide) rfl checked1810))
      (Receipt.join
        (one (F:=item1811) bank 1811 (by decide) rfl checked1811)
        (zero bank 1812 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1813) bank 1813 (by decide) rfl checked1813)
        (one (F:=item1814) bank 1814 (by decide) rfl checked1814))
      (Receipt.join
        (zero bank 1815 (by decide))
        (Receipt.join
          (one (F:=item1816) bank 1816 (by decide) rfl checked1816)
          (one (F:=item1817) bank 1817 (by decide) rfl checked1817))))

theorem part202 : Receipt bank 1818 9 21600780941456 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1818 (by decide))
        (one (F:=item1819) bank 1819 (by decide) rfl checked1819))
      (Receipt.join
        (one (F:=item1820) bank 1820 (by decide) rfl checked1820)
        (zero bank 1821 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1822) bank 1822 (by decide) rfl checked1822)
        (one (F:=item1823) bank 1823 (by decide) rfl checked1823))
      (Receipt.join
        (zero bank 1824 (by decide))
        (Receipt.join
          (one (F:=item1825) bank 1825 (by decide) rfl checked1825)
          (one (F:=item1826) bank 1826 (by decide) rfl checked1826))))

theorem part203 : Receipt bank 1827 9 10281341150192 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1827 (by decide))
        (one (F:=item1828) bank 1828 (by decide) rfl checked1828))
      (Receipt.join
        (one (F:=item1829) bank 1829 (by decide) rfl checked1829)
        (zero bank 1830 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1831) bank 1831 (by decide) rfl checked1831)
        (one (F:=item1832) bank 1832 (by decide) rfl checked1832))
      (Receipt.join
        (zero bank 1833 (by decide))
        (Receipt.join
          (one (F:=item1834) bank 1834 (by decide) rfl checked1834)
          (one (F:=item1835) bank 1835 (by decide) rfl checked1835))))

theorem part204 : Receipt bank 1836 9 13172692432672 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1836 (by decide))
        (one (F:=item1837) bank 1837 (by decide) rfl checked1837))
      (Receipt.join
        (one (F:=item1838) bank 1838 (by decide) rfl checked1838)
        (zero bank 1839 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1840) bank 1840 (by decide) rfl checked1840)
        (one (F:=item1841) bank 1841 (by decide) rfl checked1841))
      (Receipt.join
        (zero bank 1842 (by decide))
        (Receipt.join
          (one (F:=item1843) bank 1843 (by decide) rfl checked1843)
          (one (F:=item1844) bank 1844 (by decide) rfl checked1844))))

theorem part205 : Receipt bank 1845 9 13884676373424 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1845 (by decide))
        (one (F:=item1846) bank 1846 (by decide) rfl checked1846))
      (Receipt.join
        (one (F:=item1847) bank 1847 (by decide) rfl checked1847)
        (zero bank 1848 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1849) bank 1849 (by decide) rfl checked1849)
        (one (F:=item1850) bank 1850 (by decide) rfl checked1850))
      (Receipt.join
        (zero bank 1851 (by decide))
        (Receipt.join
          (one (F:=item1852) bank 1852 (by decide) rfl checked1852)
          (one (F:=item1853) bank 1853 (by decide) rfl checked1853))))

theorem part206 : Receipt bank 1854 9 12636951100368 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1854 (by decide))
        (one (F:=item1855) bank 1855 (by decide) rfl checked1855))
      (Receipt.join
        (one (F:=item1856) bank 1856 (by decide) rfl checked1856)
        (zero bank 1857 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1858) bank 1858 (by decide) rfl checked1858)
        (one (F:=item1859) bank 1859 (by decide) rfl checked1859))
      (Receipt.join
        (zero bank 1860 (by decide))
        (Receipt.join
          (one (F:=item1861) bank 1861 (by decide) rfl checked1861)
          (one (F:=item1862) bank 1862 (by decide) rfl checked1862))))

theorem part207 : Receipt bank 1863 9 10970638627552 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1863 (by decide))
        (one (F:=item1864) bank 1864 (by decide) rfl checked1864))
      (Receipt.join
        (one (F:=item1865) bank 1865 (by decide) rfl checked1865)
        (zero bank 1866 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1867) bank 1867 (by decide) rfl checked1867)
        (one (F:=item1868) bank 1868 (by decide) rfl checked1868))
      (Receipt.join
        (zero bank 1869 (by decide))
        (Receipt.join
          (one (F:=item1870) bank 1870 (by decide) rfl checked1870)
          (one (F:=item1871) bank 1871 (by decide) rfl checked1871))))

theorem part208 : Receipt bank 1872 9 15147481972560 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1872 (by decide))
        (one (F:=item1873) bank 1873 (by decide) rfl checked1873))
      (Receipt.join
        (one (F:=item1874) bank 1874 (by decide) rfl checked1874)
        (zero bank 1875 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1876) bank 1876 (by decide) rfl checked1876)
        (one (F:=item1877) bank 1877 (by decide) rfl checked1877))
      (Receipt.join
        (zero bank 1878 (by decide))
        (Receipt.join
          (one (F:=item1879) bank 1879 (by decide) rfl checked1879)
          (one (F:=item1880) bank 1880 (by decide) rfl checked1880))))

theorem part209 : Receipt bank 1881 9 15605745759456 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1881 (by decide))
        (one (F:=item1882) bank 1882 (by decide) rfl checked1882))
      (Receipt.join
        (one (F:=item1883) bank 1883 (by decide) rfl checked1883)
        (zero bank 1884 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1885) bank 1885 (by decide) rfl checked1885)
        (one (F:=item1886) bank 1886 (by decide) rfl checked1886))
      (Receipt.join
        (zero bank 1887 (by decide))
        (Receipt.join
          (one (F:=item1888) bank 1888 (by decide) rfl checked1888)
          (one (F:=item1889) bank 1889 (by decide) rfl checked1889))))

theorem part210 : Receipt bank 1890 9 9023237873744 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1890 (by decide))
        (one (F:=item1891) bank 1891 (by decide) rfl checked1891))
      (Receipt.join
        (one (F:=item1892) bank 1892 (by decide) rfl checked1892)
        (zero bank 1893 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1894) bank 1894 (by decide) rfl checked1894)
        (one (F:=item1895) bank 1895 (by decide) rfl checked1895))
      (Receipt.join
        (zero bank 1896 (by decide))
        (Receipt.join
          (one (F:=item1897) bank 1897 (by decide) rfl checked1897)
          (one (F:=item1898) bank 1898 (by decide) rfl checked1898))))

theorem part211 : Receipt bank 1899 9 18992983352192 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1899 (by decide))
        (one (F:=item1900) bank 1900 (by decide) rfl checked1900))
      (Receipt.join
        (one (F:=item1901) bank 1901 (by decide) rfl checked1901)
        (zero bank 1902 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1903) bank 1903 (by decide) rfl checked1903)
        (one (F:=item1904) bank 1904 (by decide) rfl checked1904))
      (Receipt.join
        (zero bank 1905 (by decide))
        (Receipt.join
          (one (F:=item1906) bank 1906 (by decide) rfl checked1906)
          (one (F:=item1907) bank 1907 (by decide) rfl checked1907))))

theorem part212 : Receipt bank 1908 9 10247987184464 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1908 (by decide))
        (one (F:=item1909) bank 1909 (by decide) rfl checked1909))
      (Receipt.join
        (one (F:=item1910) bank 1910 (by decide) rfl checked1910)
        (zero bank 1911 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1912) bank 1912 (by decide) rfl checked1912)
        (one (F:=item1913) bank 1913 (by decide) rfl checked1913))
      (Receipt.join
        (zero bank 1914 (by decide))
        (Receipt.join
          (one (F:=item1915) bank 1915 (by decide) rfl checked1915)
          (one (F:=item1916) bank 1916 (by decide) rfl checked1916))))

theorem part213 : Receipt bank 1917 9 9020029492848 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1917 (by decide))
        (one (F:=item1918) bank 1918 (by decide) rfl checked1918))
      (Receipt.join
        (one (F:=item1919) bank 1919 (by decide) rfl checked1919)
        (zero bank 1920 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1921) bank 1921 (by decide) rfl checked1921)
        (one (F:=item1922) bank 1922 (by decide) rfl checked1922))
      (Receipt.join
        (zero bank 1923 (by decide))
        (Receipt.join
          (one (F:=item1924) bank 1924 (by decide) rfl checked1924)
          (one (F:=item1925) bank 1925 (by decide) rfl checked1925))))

theorem part214 : Receipt bank 1926 9 9827425475248 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1926 (by decide))
        (one (F:=item1927) bank 1927 (by decide) rfl checked1927))
      (Receipt.join
        (one (F:=item1928) bank 1928 (by decide) rfl checked1928)
        (zero bank 1929 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1930) bank 1930 (by decide) rfl checked1930)
        (one (F:=item1931) bank 1931 (by decide) rfl checked1931))
      (Receipt.join
        (zero bank 1932 (by decide))
        (Receipt.join
          (one (F:=item1933) bank 1933 (by decide) rfl checked1933)
          (one (F:=item1934) bank 1934 (by decide) rfl checked1934))))

theorem part215 : Receipt bank 1935 9 18041118885296 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1935 (by decide))
        (one (F:=item1936) bank 1936 (by decide) rfl checked1936))
      (Receipt.join
        (one (F:=item1937) bank 1937 (by decide) rfl checked1937)
        (zero bank 1938 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1939) bank 1939 (by decide) rfl checked1939)
        (one (F:=item1940) bank 1940 (by decide) rfl checked1940))
      (Receipt.join
        (zero bank 1941 (by decide))
        (Receipt.join
          (one (F:=item1942) bank 1942 (by decide) rfl checked1942)
          (one (F:=item1943) bank 1943 (by decide) rfl checked1943))))

theorem part216 : Receipt bank 1944 9 11117004358688 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1944 (by decide))
        (one (F:=item1945) bank 1945 (by decide) rfl checked1945))
      (Receipt.join
        (one (F:=item1946) bank 1946 (by decide) rfl checked1946)
        (zero bank 1947 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1948) bank 1948 (by decide) rfl checked1948)
        (one (F:=item1949) bank 1949 (by decide) rfl checked1949))
      (Receipt.join
        (zero bank 1950 (by decide))
        (Receipt.join
          (one (F:=item1951) bank 1951 (by decide) rfl checked1951)
          (one (F:=item1952) bank 1952 (by decide) rfl checked1952))))

theorem part217 : Receipt bank 1953 9 11840733052112 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1953 (by decide))
        (one (F:=item1954) bank 1954 (by decide) rfl checked1954))
      (Receipt.join
        (one (F:=item1955) bank 1955 (by decide) rfl checked1955)
        (zero bank 1956 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1957) bank 1957 (by decide) rfl checked1957)
        (one (F:=item1958) bank 1958 (by decide) rfl checked1958))
      (Receipt.join
        (zero bank 1959 (by decide))
        (Receipt.join
          (one (F:=item1960) bank 1960 (by decide) rfl checked1960)
          (one (F:=item1961) bank 1961 (by decide) rfl checked1961))))

theorem part218 : Receipt bank 1962 9 12242636940344 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1962 (by decide))
        (one (F:=item1963) bank 1963 (by decide) rfl checked1963))
      (Receipt.join
        (one (F:=item1964) bank 1964 (by decide) rfl checked1964)
        (zero bank 1965 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1966) bank 1966 (by decide) rfl checked1966)
        (one (F:=item1967) bank 1967 (by decide) rfl checked1967))
      (Receipt.join
        (zero bank 1968 (by decide))
        (Receipt.join
          (one (F:=item1969) bank 1969 (by decide) rfl checked1969)
          (one (F:=item1970) bank 1970 (by decide) rfl checked1970))))

theorem part219 : Receipt bank 1971 9 7455873741568 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1971 (by decide))
        (one (F:=item1972) bank 1972 (by decide) rfl checked1972))
      (Receipt.join
        (one (F:=item1973) bank 1973 (by decide) rfl checked1973)
        (zero bank 1974 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1975) bank 1975 (by decide) rfl checked1975)
        (one (F:=item1976) bank 1976 (by decide) rfl checked1976))
      (Receipt.join
        (zero bank 1977 (by decide))
        (Receipt.join
          (one (F:=item1978) bank 1978 (by decide) rfl checked1978)
          (one (F:=item1979) bank 1979 (by decide) rfl checked1979))))

theorem part220 : Receipt bank 1980 9 15073539280496 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1980 (by decide))
        (one (F:=item1981) bank 1981 (by decide) rfl checked1981))
      (Receipt.join
        (one (F:=item1982) bank 1982 (by decide) rfl checked1982)
        (zero bank 1983 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1984) bank 1984 (by decide) rfl checked1984)
        (one (F:=item1985) bank 1985 (by decide) rfl checked1985))
      (Receipt.join
        (zero bank 1986 (by decide))
        (Receipt.join
          (one (F:=item1987) bank 1987 (by decide) rfl checked1987)
          (one (F:=item1988) bank 1988 (by decide) rfl checked1988))))

theorem part221 : Receipt bank 1989 9 9585571535328 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1989 (by decide))
        (one (F:=item1990) bank 1990 (by decide) rfl checked1990))
      (Receipt.join
        (one (F:=item1991) bank 1991 (by decide) rfl checked1991)
        (zero bank 1992 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item1993) bank 1993 (by decide) rfl checked1993)
        (one (F:=item1994) bank 1994 (by decide) rfl checked1994))
      (Receipt.join
        (zero bank 1995 (by decide))
        (Receipt.join
          (one (F:=item1996) bank 1996 (by decide) rfl checked1996)
          (one (F:=item1997) bank 1997 (by decide) rfl checked1997))))

theorem part222 : Receipt bank 1998 9 12141963616064 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 1998 (by decide))
        (one (F:=item1999) bank 1999 (by decide) rfl checked1999))
      (Receipt.join
        (one (F:=item2000) bank 2000 (by decide) rfl checked2000)
        (zero bank 2001 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2002) bank 2002 (by decide) rfl checked2002)
        (one (F:=item2003) bank 2003 (by decide) rfl checked2003))
      (Receipt.join
        (zero bank 2004 (by decide))
        (Receipt.join
          (one (F:=item2005) bank 2005 (by decide) rfl checked2005)
          (one (F:=item2006) bank 2006 (by decide) rfl checked2006))))

theorem part223 : Receipt bank 2007 9 11979732292624 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2007 (by decide))
        (one (F:=item2008) bank 2008 (by decide) rfl checked2008))
      (Receipt.join
        (one (F:=item2009) bank 2009 (by decide) rfl checked2009)
        (zero bank 2010 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2011) bank 2011 (by decide) rfl checked2011)
        (one (F:=item2012) bank 2012 (by decide) rfl checked2012))
      (Receipt.join
        (zero bank 2013 (by decide))
        (Receipt.join
          (one (F:=item2014) bank 2014 (by decide) rfl checked2014)
          (one (F:=item2015) bank 2015 (by decide) rfl checked2015))))

theorem part224 : Receipt bank 2016 9 11265907481504 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2016 (by decide))
        (one (F:=item2017) bank 2017 (by decide) rfl checked2017))
      (Receipt.join
        (one (F:=item2018) bank 2018 (by decide) rfl checked2018)
        (zero bank 2019 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2020) bank 2020 (by decide) rfl checked2020)
        (one (F:=item2021) bank 2021 (by decide) rfl checked2021))
      (Receipt.join
        (zero bank 2022 (by decide))
        (Receipt.join
          (one (F:=item2023) bank 2023 (by decide) rfl checked2023)
          (one (F:=item2024) bank 2024 (by decide) rfl checked2024))))

theorem part225 : Receipt bank 2025 9 7981055677936 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2025 (by decide))
        (one (F:=item2026) bank 2026 (by decide) rfl checked2026))
      (Receipt.join
        (one (F:=item2027) bank 2027 (by decide) rfl checked2027)
        (zero bank 2028 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2029) bank 2029 (by decide) rfl checked2029)
        (one (F:=item2030) bank 2030 (by decide) rfl checked2030))
      (Receipt.join
        (zero bank 2031 (by decide))
        (Receipt.join
          (one (F:=item2032) bank 2032 (by decide) rfl checked2032)
          (one (F:=item2033) bank 2033 (by decide) rfl checked2033))))

theorem part226 : Receipt bank 2034 9 11326375083072 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2034 (by decide))
        (one (F:=item2035) bank 2035 (by decide) rfl checked2035))
      (Receipt.join
        (one (F:=item2036) bank 2036 (by decide) rfl checked2036)
        (zero bank 2037 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2038) bank 2038 (by decide) rfl checked2038)
        (one (F:=item2039) bank 2039 (by decide) rfl checked2039))
      (Receipt.join
        (zero bank 2040 (by decide))
        (Receipt.join
          (one (F:=item2041) bank 2041 (by decide) rfl checked2041)
          (one (F:=item2042) bank 2042 (by decide) rfl checked2042))))

theorem part227 : Receipt bank 2043 9 32571279903712 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2043 (by decide))
        (one (F:=item2044) bank 2044 (by decide) rfl checked2044))
      (Receipt.join
        (one (F:=item2045) bank 2045 (by decide) rfl checked2045)
        (zero bank 2046 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2047) bank 2047 (by decide) rfl checked2047)
        (one (F:=item2048) bank 2048 (by decide) rfl checked2048))
      (Receipt.join
        (zero bank 2049 (by decide))
        (Receipt.join
          (one (F:=item2050) bank 2050 (by decide) rfl checked2050)
          (one (F:=item2051) bank 2051 (by decide) rfl checked2051))))

theorem part228 : Receipt bank 2052 9 8276776649584 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2052 (by decide))
        (one (F:=item2053) bank 2053 (by decide) rfl checked2053))
      (Receipt.join
        (one (F:=item2054) bank 2054 (by decide) rfl checked2054)
        (zero bank 2055 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2056) bank 2056 (by decide) rfl checked2056)
        (one (F:=item2057) bank 2057 (by decide) rfl checked2057))
      (Receipt.join
        (zero bank 2058 (by decide))
        (Receipt.join
          (one (F:=item2059) bank 2059 (by decide) rfl checked2059)
          (one (F:=item2060) bank 2060 (by decide) rfl checked2060))))

theorem part229 : Receipt bank 2061 9 17796131310992 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2061 (by decide))
        (one (F:=item2062) bank 2062 (by decide) rfl checked2062))
      (Receipt.join
        (one (F:=item2063) bank 2063 (by decide) rfl checked2063)
        (zero bank 2064 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2065) bank 2065 (by decide) rfl checked2065)
        (one (F:=item2066) bank 2066 (by decide) rfl checked2066))
      (Receipt.join
        (zero bank 2067 (by decide))
        (Receipt.join
          (one (F:=item2068) bank 2068 (by decide) rfl checked2068)
          (one (F:=item2069) bank 2069 (by decide) rfl checked2069))))

theorem part230 : Receipt bank 2070 9 8291052310016 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2070 (by decide))
        (one (F:=item2071) bank 2071 (by decide) rfl checked2071))
      (Receipt.join
        (one (F:=item2072) bank 2072 (by decide) rfl checked2072)
        (zero bank 2073 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2074) bank 2074 (by decide) rfl checked2074)
        (one (F:=item2075) bank 2075 (by decide) rfl checked2075))
      (Receipt.join
        (zero bank 2076 (by decide))
        (Receipt.join
          (one (F:=item2077) bank 2077 (by decide) rfl checked2077)
          (one (F:=item2078) bank 2078 (by decide) rfl checked2078))))

theorem part231 : Receipt bank 2079 9 9914852302784 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2079 (by decide))
        (one (F:=item2080) bank 2080 (by decide) rfl checked2080))
      (Receipt.join
        (one (F:=item2081) bank 2081 (by decide) rfl checked2081)
        (zero bank 2082 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2083) bank 2083 (by decide) rfl checked2083)
        (one (F:=item2084) bank 2084 (by decide) rfl checked2084))
      (Receipt.join
        (zero bank 2085 (by decide))
        (Receipt.join
          (one (F:=item2086) bank 2086 (by decide) rfl checked2086)
          (one (F:=item2087) bank 2087 (by decide) rfl checked2087))))

theorem part232 : Receipt bank 2088 9 18834751117872 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2088 (by decide))
        (one (F:=item2089) bank 2089 (by decide) rfl checked2089))
      (Receipt.join
        (one (F:=item2090) bank 2090 (by decide) rfl checked2090)
        (zero bank 2091 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2092) bank 2092 (by decide) rfl checked2092)
        (one (F:=item2093) bank 2093 (by decide) rfl checked2093))
      (Receipt.join
        (zero bank 2094 (by decide))
        (Receipt.join
          (one (F:=item2095) bank 2095 (by decide) rfl checked2095)
          (one (F:=item2096) bank 2096 (by decide) rfl checked2096))))

theorem part233 : Receipt bank 2097 9 20053321847072 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2097 (by decide))
        (one (F:=item2098) bank 2098 (by decide) rfl checked2098))
      (Receipt.join
        (one (F:=item2099) bank 2099 (by decide) rfl checked2099)
        (zero bank 2100 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2101) bank 2101 (by decide) rfl checked2101)
        (one (F:=item2102) bank 2102 (by decide) rfl checked2102))
      (Receipt.join
        (zero bank 2103 (by decide))
        (Receipt.join
          (one (F:=item2104) bank 2104 (by decide) rfl checked2104)
          (one (F:=item2105) bank 2105 (by decide) rfl checked2105))))

theorem part234 : Receipt bank 2106 9 10726060276544 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2106 (by decide))
        (one (F:=item2107) bank 2107 (by decide) rfl checked2107))
      (Receipt.join
        (one (F:=item2108) bank 2108 (by decide) rfl checked2108)
        (zero bank 2109 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2110) bank 2110 (by decide) rfl checked2110)
        (one (F:=item2111) bank 2111 (by decide) rfl checked2111))
      (Receipt.join
        (zero bank 2112 (by decide))
        (Receipt.join
          (one (F:=item2113) bank 2113 (by decide) rfl checked2113)
          (one (F:=item2114) bank 2114 (by decide) rfl checked2114))))

theorem part235 : Receipt bank 2115 9 17417160209776 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2115 (by decide))
        (one (F:=item2116) bank 2116 (by decide) rfl checked2116))
      (Receipt.join
        (one (F:=item2117) bank 2117 (by decide) rfl checked2117)
        (zero bank 2118 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2119) bank 2119 (by decide) rfl checked2119)
        (one (F:=item2120) bank 2120 (by decide) rfl checked2120))
      (Receipt.join
        (zero bank 2121 (by decide))
        (Receipt.join
          (one (F:=item2122) bank 2122 (by decide) rfl checked2122)
          (one (F:=item2123) bank 2123 (by decide) rfl checked2123))))

theorem part236 : Receipt bank 2124 9 19556800009336 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2124 (by decide))
        (one (F:=item2125) bank 2125 (by decide) rfl checked2125))
      (Receipt.join
        (one (F:=item2126) bank 2126 (by decide) rfl checked2126)
        (zero bank 2127 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2128) bank 2128 (by decide) rfl checked2128)
        (one (F:=item2129) bank 2129 (by decide) rfl checked2129))
      (Receipt.join
        (zero bank 2130 (by decide))
        (Receipt.join
          (one (F:=item2131) bank 2131 (by decide) rfl checked2131)
          (one (F:=item2132) bank 2132 (by decide) rfl checked2132))))

theorem part237 : Receipt bank 2133 9 8673729979904 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2133 (by decide))
        (one (F:=item2134) bank 2134 (by decide) rfl checked2134))
      (Receipt.join
        (one (F:=item2135) bank 2135 (by decide) rfl checked2135)
        (zero bank 2136 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2137) bank 2137 (by decide) rfl checked2137)
        (one (F:=item2138) bank 2138 (by decide) rfl checked2138))
      (Receipt.join
        (zero bank 2139 (by decide))
        (Receipt.join
          (one (F:=item2140) bank 2140 (by decide) rfl checked2140)
          (one (F:=item2141) bank 2141 (by decide) rfl checked2141))))

theorem part238 : Receipt bank 2142 9 16457039351024 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2142 (by decide))
        (one (F:=item2143) bank 2143 (by decide) rfl checked2143))
      (Receipt.join
        (one (F:=item2144) bank 2144 (by decide) rfl checked2144)
        (zero bank 2145 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2146) bank 2146 (by decide) rfl checked2146)
        (one (F:=item2147) bank 2147 (by decide) rfl checked2147))
      (Receipt.join
        (zero bank 2148 (by decide))
        (Receipt.join
          (one (F:=item2149) bank 2149 (by decide) rfl checked2149)
          (one (F:=item2150) bank 2150 (by decide) rfl checked2150))))

theorem part239 : Receipt bank 2151 9 11142496746512 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2151 (by decide))
        (one (F:=item2152) bank 2152 (by decide) rfl checked2152))
      (Receipt.join
        (one (F:=item2153) bank 2153 (by decide) rfl checked2153)
        (zero bank 2154 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2155) bank 2155 (by decide) rfl checked2155)
        (one (F:=item2156) bank 2156 (by decide) rfl checked2156))
      (Receipt.join
        (zero bank 2157 (by decide))
        (Receipt.join
          (one (F:=item2158) bank 2158 (by decide) rfl checked2158)
          (one (F:=item2159) bank 2159 (by decide) rfl checked2159))))

theorem part240 : Receipt bank 2160 9 11534680008000 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2160 (by decide))
        (one (F:=item2161) bank 2161 (by decide) rfl checked2161))
      (Receipt.join
        (one (F:=item2162) bank 2162 (by decide) rfl checked2162)
        (zero bank 2163 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2164) bank 2164 (by decide) rfl checked2164)
        (one (F:=item2165) bank 2165 (by decide) rfl checked2165))
      (Receipt.join
        (zero bank 2166 (by decide))
        (Receipt.join
          (one (F:=item2167) bank 2167 (by decide) rfl checked2167)
          (one (F:=item2168) bank 2168 (by decide) rfl checked2168))))

theorem part241 : Receipt bank 2169 9 15028201896448 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2169 (by decide))
        (one (F:=item2170) bank 2170 (by decide) rfl checked2170))
      (Receipt.join
        (one (F:=item2171) bank 2171 (by decide) rfl checked2171)
        (zero bank 2172 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2173) bank 2173 (by decide) rfl checked2173)
        (one (F:=item2174) bank 2174 (by decide) rfl checked2174))
      (Receipt.join
        (zero bank 2175 (by decide))
        (Receipt.join
          (one (F:=item2176) bank 2176 (by decide) rfl checked2176)
          (one (F:=item2177) bank 2177 (by decide) rfl checked2177))))

theorem part242 : Receipt bank 2178 9 35317125183456 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 2178 (by decide))
        (one (F:=item2179) bank 2179 (by decide) rfl checked2179))
      (Receipt.join
        (one (F:=item2180) bank 2180 (by decide) rfl checked2180)
        (zero bank 2181 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item2182) bank 2182 (by decide) rfl checked2182)
        (one (F:=item2183) bank 2183 (by decide) rfl checked2183))
      (Receipt.join
        (zero bank 2184 (by decide))
        (Receipt.join
          (one (F:=item2185) bank 2185 (by decide) rfl checked2185)
          (one (F:=item2186) bank 2186 (by decide) rfl checked2186))))

theorem aggregate : Receipt bank 0 2187 3152037862702040 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (Receipt.join
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part0)
                (Receipt.join
                  (part1)
                  (part2)))
              (Receipt.join
                (Receipt.join
                  (part3)
                  (part4))
                (Receipt.join
                  (part5)
                  (part6))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part7)
                  (part8))
                (Receipt.join
                  (part9)
                  (part10)))
              (Receipt.join
                (Receipt.join
                  (part11)
                  (part12))
                (Receipt.join
                  (part13)
                  (part14)))))
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part15)
                (Receipt.join
                  (part16)
                  (part17)))
              (Receipt.join
                (Receipt.join
                  (part18)
                  (part19))
                (Receipt.join
                  (part20)
                  (part21))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part22)
                  (part23))
                (Receipt.join
                  (part24)
                  (part25)))
              (Receipt.join
                (Receipt.join
                  (part26)
                  (part27))
                (Receipt.join
                  (part28)
                  (part29))))))
        (Receipt.join
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part30)
                (Receipt.join
                  (part31)
                  (part32)))
              (Receipt.join
                (Receipt.join
                  (part33)
                  (part34))
                (Receipt.join
                  (part35)
                  (part36))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part37)
                  (part38))
                (Receipt.join
                  (part39)
                  (part40)))
              (Receipt.join
                (Receipt.join
                  (part41)
                  (part42))
                (Receipt.join
                  (part43)
                  (part44)))))
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part45)
                (Receipt.join
                  (part46)
                  (part47)))
              (Receipt.join
                (Receipt.join
                  (part48)
                  (part49))
                (Receipt.join
                  (part50)
                  (part51))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part52)
                  (part53))
                (Receipt.join
                  (part54)
                  (part55)))
              (Receipt.join
                (Receipt.join
                  (part56)
                  (part57))
                (Receipt.join
                  (part58)
                  (part59)))))))
      (Receipt.join
        (Receipt.join
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part60)
                (Receipt.join
                  (part61)
                  (part62)))
              (Receipt.join
                (Receipt.join
                  (part63)
                  (part64))
                (Receipt.join
                  (part65)
                  (part66))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part67)
                  (part68))
                (Receipt.join
                  (part69)
                  (part70)))
              (Receipt.join
                (Receipt.join
                  (part71)
                  (part72))
                (Receipt.join
                  (part73)
                  (part74)))))
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part75)
                (Receipt.join
                  (part76)
                  (part77)))
              (Receipt.join
                (Receipt.join
                  (part78)
                  (part79))
                (Receipt.join
                  (part80)
                  (part81))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part82)
                  (part83))
                (Receipt.join
                  (part84)
                  (part85)))
              (Receipt.join
                (Receipt.join
                  (part86)
                  (part87))
                (Receipt.join
                  (part88)
                  (part89))))))
        (Receipt.join
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part90)
                (Receipt.join
                  (part91)
                  (part92)))
              (Receipt.join
                (Receipt.join
                  (part93)
                  (part94))
                (Receipt.join
                  (part95)
                  (part96))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part97)
                  (part98))
                (Receipt.join
                  (part99)
                  (part100)))
              (Receipt.join
                (Receipt.join
                  (part101)
                  (part102))
                (Receipt.join
                  (part103)
                  (part104)))))
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part105)
                  (part106))
                (Receipt.join
                  (part107)
                  (part108)))
              (Receipt.join
                (Receipt.join
                  (part109)
                  (part110))
                (Receipt.join
                  (part111)
                  (part112))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part113)
                  (part114))
                (Receipt.join
                  (part115)
                  (part116)))
              (Receipt.join
                (Receipt.join
                  (part117)
                  (part118))
                (Receipt.join
                  (part119)
                  (part120))))))))
    (Receipt.join
      (Receipt.join
        (Receipt.join
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part121)
                (Receipt.join
                  (part122)
                  (part123)))
              (Receipt.join
                (Receipt.join
                  (part124)
                  (part125))
                (Receipt.join
                  (part126)
                  (part127))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part128)
                  (part129))
                (Receipt.join
                  (part130)
                  (part131)))
              (Receipt.join
                (Receipt.join
                  (part132)
                  (part133))
                (Receipt.join
                  (part134)
                  (part135)))))
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part136)
                (Receipt.join
                  (part137)
                  (part138)))
              (Receipt.join
                (Receipt.join
                  (part139)
                  (part140))
                (Receipt.join
                  (part141)
                  (part142))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part143)
                  (part144))
                (Receipt.join
                  (part145)
                  (part146)))
              (Receipt.join
                (Receipt.join
                  (part147)
                  (part148))
                (Receipt.join
                  (part149)
                  (part150))))))
        (Receipt.join
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part151)
                (Receipt.join
                  (part152)
                  (part153)))
              (Receipt.join
                (Receipt.join
                  (part154)
                  (part155))
                (Receipt.join
                  (part156)
                  (part157))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part158)
                  (part159))
                (Receipt.join
                  (part160)
                  (part161)))
              (Receipt.join
                (Receipt.join
                  (part162)
                  (part163))
                (Receipt.join
                  (part164)
                  (part165)))))
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part166)
                  (part167))
                (Receipt.join
                  (part168)
                  (part169)))
              (Receipt.join
                (Receipt.join
                  (part170)
                  (part171))
                (Receipt.join
                  (part172)
                  (part173))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part174)
                  (part175))
                (Receipt.join
                  (part176)
                  (part177)))
              (Receipt.join
                (Receipt.join
                  (part178)
                  (part179))
                (Receipt.join
                  (part180)
                  (part181)))))))
      (Receipt.join
        (Receipt.join
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part182)
                (Receipt.join
                  (part183)
                  (part184)))
              (Receipt.join
                (Receipt.join
                  (part185)
                  (part186))
                (Receipt.join
                  (part187)
                  (part188))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part189)
                  (part190))
                (Receipt.join
                  (part191)
                  (part192)))
              (Receipt.join
                (Receipt.join
                  (part193)
                  (part194))
                (Receipt.join
                  (part195)
                  (part196)))))
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part197)
                (Receipt.join
                  (part198)
                  (part199)))
              (Receipt.join
                (Receipt.join
                  (part200)
                  (part201))
                (Receipt.join
                  (part202)
                  (part203))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part204)
                  (part205))
                (Receipt.join
                  (part206)
                  (part207)))
              (Receipt.join
                (Receipt.join
                  (part208)
                  (part209))
                (Receipt.join
                  (part210)
                  (part211))))))
        (Receipt.join
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (part212)
                (Receipt.join
                  (part213)
                  (part214)))
              (Receipt.join
                (Receipt.join
                  (part215)
                  (part216))
                (Receipt.join
                  (part217)
                  (part218))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part219)
                  (part220))
                (Receipt.join
                  (part221)
                  (part222)))
              (Receipt.join
                (Receipt.join
                  (part223)
                  (part224))
                (Receipt.join
                  (part225)
                  (part226)))))
          (Receipt.join
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part227)
                  (part228))
                (Receipt.join
                  (part229)
                  (part230)))
              (Receipt.join
                (Receipt.join
                  (part231)
                  (part232))
                (Receipt.join
                  (part233)
                  (part234))))
            (Receipt.join
              (Receipt.join
                (Receipt.join
                  (part235)
                  (part236))
                (Receipt.join
                  (part237)
                  (part238)))
              (Receipt.join
                (Receipt.join
                  (part239)
                  (part240))
                (Receipt.join
                  (part241)
                  (part242))))))))
#print axioms aggregate

end CollatzLocal.Frugal.Gain.Books.Account
end
